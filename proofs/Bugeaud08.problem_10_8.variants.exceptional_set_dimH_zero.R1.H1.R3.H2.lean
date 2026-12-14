import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Real.Basic
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.UniformSpace.OfCompactT2

/-! The p-adic Littlewood exceptional set has Hausdorff dimension zero. -/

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


abbrev Ambient (p : ℕ) [Fact p.Prime] := SL(2, ℝ) × SL(2, ℚ_[p])

noncomputable def diagonal (p : ℕ) [Fact p.Prime] : SL(2, LocalizedIntegers p) →* Ambient p :=
  (map (toReals p)).prod (map (toPadics p))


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


/-- The time `n` element in the real diagonal direction. -/
noncomputable def realTime (p : ℕ) [Fact p.Prime] (n : ℕ) : Ambient p :=
  (diag2 (Real.exp (n : ℝ))⁻¹ (inv_ne_zero (Real.exp_ne_zero _)), 1)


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


open BugeaudStrongApproximation BugeaudCompactTrapping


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


/-- The diagonal cone action, separated from the initial real unipotent. -/
noncomputable def coneTime (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (r : ℝ) (hr : 1 ≤ r) : Ambient p :=
  (diag2 (r * (p : ℝ) ^ m)⁻¹ (inv_ne_zero (mul_ne_zero
      (zero_lt_one.trans_le hr).ne' (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))),
    diag2 ((p : ℚ_[p]) ^ m)⁻¹
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))))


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


/-- Points in the quotient whose full forward cone stays in the compact
trapping region. This is the invariant compact set used in the entropy input. -/
def ConeTrappingCore (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p)) : Set (SliceQuotient p) :=
  {x | ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), coneTime p m r hr • x ∈ K}


/-- The full cone acts forward on the trapped core. -/
theorem coneTrappingCore_invariant (p : ℕ) [Fact p.Prime] (K : Set (SliceQuotient p))
    (k : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    MapsTo (fun x => coneTime p k s hs • x) (ConeTrappingCore p K) (ConeTrappingCore p K) := by
  intro x hx m r hr
  rw [← mul_smul, coneTime_mul]
  exact hx _ _ _


end BugeaudEntropyCovers

end

/- BugeaudArithmeticPolish -/
section

/- Polish structure on the S-arithmetic quotient used for conditional
probability kernels. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Matrix MeasureTheory Set TopologicalSpace Topology UniformSpace
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- A locally compact second-countable Hausdorff space is Polish. Its
image in a compatible metric completion is open. -/
theorem polishSpace_of_locallyCompact_secondCountable {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] : PolishSpace X := by
  let : T3Space X := inferInstance
  let : MetrizableSpace X := inferInstance
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let j : X → Completion X := fun x => x
  have hj : IsEmbedding j := (Completion.isUniformEmbedding_coe X).isEmbedding
  have hDense : Dense (range j) := Completion.denseRange_coe
  have hOpen : IsOpen (range j) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,rfl⟩
    obtain ⟨K,hK,hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨U,hUK,hU,hUx⟩ := _root_.mem_nhds_iff.mp hKx
    obtain ⟨V,hV,hpre⟩ := hj.isInducing.isOpen_iff.mp hU
    have hVx : j x ∈ V := by rwa [← hpre] at hUx
    have hsub : V ∩ range j ⊆ j '' K := by
      rintro _ ⟨hy,⟨y,rfl⟩⟩
      have hyU : y ∈ j ⁻¹' V := hy
      rw [hpre] at hyU
      exact ⟨y,hUK hyU,rfl⟩
    have hVrange : V ⊆ range j := (hDense.open_subset_closure_inter hV).trans
      (((hK.image hj.continuous).isClosed.closure_subset_iff.mpr hsub).trans (image_subset_range _ _))
    exact mem_of_superset (hV.mem_nhds hVx) hVrange
  let : PolishSpace (Completion X) := inferInstance
  let : PolishSpace (range j) := hOpen.polishSpace
  exact hj.toHomeomorph.isClosedEmbedding.polishSpace

theorem ambient_secondCountable (p : ℕ) [Fact p.Prime] : SecondCountableTopology (Ambient p) := by
  let : SeparableSpace ℚ_[p] := SeparableSpace.of_denseRange (fun q : ℚ => (q : ℚ_[p]))
    (Padic.denseRange_ratCast p)
  let : SecondCountableTopology ℚ_[p] := inferInstance
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[p]))
  let : SecondCountableTopology (SL(2,ℝ)) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SL(2,ℚ_[p])) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p])).isEmbedding.secondCountableTopology
  exact inferInstanceAs (SecondCountableTopology (SL(2,ℝ) × SL(2,ℚ_[p])))

/-- The arithmetic deck group is countable. -/
theorem diagonal_range_countable (p : ℕ) [Fact p.Prime] : Countable ((diagonal p).range) := by
  let : SecondCountableTopology (Ambient p) := ambient_secondCountable p
  let : DiscreteTopology ((diagonal p).range) := BugeaudCompactTrapping.discrete_diagonal p
  exact separableSpace_iff_countable.mp inferInstance

theorem sliceQuotient_polish (p : ℕ) [Fact p.Prime] : PolishSpace (SliceQuotient p) := by
  let : T2Space (SliceQuotient p) := sliceQuotient_t2Space p
  let : SecondCountableTopology (Ambient p) := ambient_secondCountable p
  let : SecondCountableTopology (SliceQuotient p) :=
    (QuotientGroup.isQuotientMap_mk (diagonal p).range).secondCountableTopology
      QuotientGroup.isOpenMap_coe
  let : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  let : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[p]))
  let : LocallyCompactSpace (SL(2,ℝ)) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).locallyCompactSpace
  let : LocallyCompactSpace (SL(2,ℚ_[p])) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p])).locallyCompactSpace
  let : LocallyCompactSpace (Ambient p) := inferInstanceAs (LocallyCompactSpace (SL(2,ℝ) × SL(2,ℚ_[p])))
  let : LocallyCompactSpace (SliceQuotient p) := QuotientGroup.instLocallyCompactSpace (diagonal p).range
  exact polishSpace_of_locallyCompact_secondCountable

end Bugeaud

end

/- BugeaudCommutingMeasures -/
section

/- Compact averaging for two commuting maps, as in the invariant-measure
step of Einsiedler and Kleinbock's p-adic Littlewood argument. -/

namespace Bugeaud

open Filter Finset Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

variable {X : Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]


end Bugeaud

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


/-- The cell specified by a finite sequence of visits. -/
def itineraryCell (f : X → X) (cells : ι → Set X) {n : ℕ} (word : Fin n → ι) : Set X :=
  ⋂ t : Fin n, (f^[t.val]) ⁻¹' cells (word t)


/-- The entropy rate of the given cells, expressed as the infimum of
normalized block entropies. -/
noncomputable def itineraryEntropyRate [Fintype ι] (f : X → X) (cells : ι → Set X)
    (ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨅ n : ℕ, ENNReal.ofReal (finiteCellEntropy
    (itineraryCell f cells (n := n+1)) ν / (n+1 : ℝ))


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


variable {X ι : Type*} [MeasurableSpace X]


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


/-- The supremum of entropy rates over finite measurable partitions. -/
noncomputable def measureEntropy (f : X → X) (ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (P : Fin k → Set X) (_ : ∀ x : X, ∃! i, x ∈ P i)
    (_ : ∀ i, MeasurableSet (P i)), itineraryEntropyRate f P ν

theorem itineraryEntropyRate_le_measureEntropy (f : X → X) (ν : ProbabilityMeasure X)
    (k : ℕ) (P : Fin k → Set X) (hP : ∀ x : X, ∃! i, x ∈ P i)
    (hm : ∀ i, MeasurableSet (P i)) : itineraryEntropyRate f P ν ≤ measureEntropy f ν := by
  unfold measureEntropy
  exact le_iSup_of_le k (le_iSup_of_le P (by rw [iSup_pos hP,iSup_pos hm]))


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


variable (p : ℕ) [Fact p.Prime] [MeasurableSpace (SliceQuotient p)]

noncomputable def realDiagonalAction (r : {s : ℝ // 0 < s}) (x : SliceQuotient p) :
    SliceQuotient p := ((diag2 r.val r.property.ne',1) : Ambient p) • x

noncomputable def fullConeAction (a : ConeParameter) (x : SliceQuotient p) : SliceQuotient p :=
  coneTime p a.1 a.2 a.2.property • x

noncomputable def realTimeOneAction (x : SliceQuotient p) : SliceQuotient p :=
  realTime p 1 • x


def RealDiagonalInvariant (ν : ProbabilityMeasure (SliceQuotient p)) : Prop :=
  ∀ r, MeasurePreserving (realDiagonalAction p r) (ν : Measure (SliceQuotient p)) ν


def ConeInvariant (ν : ProbabilityMeasure (SliceQuotient p)) : Prop :=
  ∀ a, MeasurePreserving (fullConeAction p a) (ν : Measure (SliceQuotient p)) ν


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


end Bugeaud

end

/- BugeaudUnipotentEscape -/
section

/-
The real diagonal and one real horocyclic subgroup already exclude
compact support in the quotient. This is the conclusion needed from
Lindenstrauss's Theorem 7.1.
-/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Matrix.SpecialLinearGroup
open MeasureTheory Set
open scoped Matrix MatrixGroups ENNReal

/-- Upper unipotent element in the real factor. -/
noncomputable def upperUnipotent (p : ℕ) [Fact p.Prime] (s : ℝ) : Ambient p :=
  (transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one s,1)

private theorem map_single_column {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (k : Fin 2) (c : R) :
    e ∘ Pi.single k c = Pi.single k (e c) := by
  funext j
  by_cases hj : j = k
  · subst j
    simp
  · simp [Function.comp_apply,hj]

private theorem exists_short_after_upper_diagonal (p : ℕ) [hp : Fact p.Prime]
    (g : Ambient p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (r : {s : ℝ // 0 < s}) (s : ℝ),
      ¬ NoShortPairedVector p δ ((((diag2 r.val r.property.ne',1) : Ambient p) *
        upperUnipotent p s) * g) := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 2, g.1 1 k ≠ 0 := by
    by_contra! h
    have hdet : g.1 0 0*g.1 1 1 - g.1 0 1*g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.1.prop
    simp [h 0,h 1] at hdet
  let C := max ‖g.2 0 k‖ ‖g.2 1 k‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    ((norm_nonneg (g.2 0 k)).trans (le_max_left _ _)) zero_lt_one
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p (div_pos hδ hC)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  let z : Fin 2 → LocalizedIntegers p := Pi.single k ((p : LocalizedIntegers p)^m)
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg (fun w : Fin 2 → LocalizedIntegers p => toReals p (w k)) he
    exact (pow_pos hpR m).ne' (by simpa [z] using h)
  let w := g.1.val *ᵥ (toReals p ∘ z)
  have hw1 : w 1 = g.1 1 k * (p : ℝ)^m := by
    dsimp [w,z]
    rw [map_single_column,map_pow,map_natCast,Matrix.mulVec_single]
    rfl
  have hw : w 1 ≠ 0 := by
    rw [hw1]
    exact mul_ne_zero hk (pow_ne_zero _ hpR.ne')
  let a := (δ/2) / |w 1|
  have ha : 0 < a := div_pos (half_pos hδ) (abs_pos.mpr hw)
  let r : {s : ℝ // 0 < s} := ⟨a⁻¹, inv_pos.mpr ha⟩
  let t := -(w 0)/w 1
  let v : Ambient p := (((diag2 r.val r.property.ne',1) : Ambient p) *
    upperUnipotent p t) * g
  let u := (upperUnipotent p t).1
  have hu0 : (u.val *ᵥ w) 0 = 0 := by
    simp [u, upperUnipotent, transvection_coe, Matrix.mulVec, dotProduct,
      Matrix.single, Fin.sum_univ_two, t, div_mul_cancel₀ _ hw]
  have hu1 : (u.val *ᵥ w) 1 = w 1 := by
    simp [u, upperUnipotent, transvection_coe, Matrix.mulVec, dotProduct,
      Matrix.single, Fin.sum_univ_two]
  have hvecR : (pairedVector p v z).1 = (diag2 r.val r.property.ne').val *ᵥ (u.val *ᵥ w) := by
    change (((diag2 r.val r.property.ne' * u) * g.1).val *ᵥ (toReals p ∘ z)) = _
    rw [coe_mul,← Matrix.mulVec_mulVec,coe_mul,← Matrix.mulVec_mulVec]
  have hvecP (i : Fin 2) : (pairedVector p v z).2 i = g.2 i k * (p : ℚ_[p])^m := by
    have hpr : v.2 = g.2 := by simp [v,upperUnipotent]
    simp only [pairedVector,hpr,z]
    rw [map_single_column,map_pow,map_natCast,Matrix.mulVec_single]
    rfl
  refine ⟨r,t,fun h => h z hz ⟨?_,?_⟩⟩
  · rw [hvecR]
    have hD0 (y : Fin 2 → ℝ) :
        ((diag2 r.val r.property.ne').val *ᵥ y) 0 = r.val * y 0 := by
      simp [diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have hD1 (y : Fin 2 → ℝ) :
        ((diag2 r.val r.property.ne').val *ᵥ y) 1 = a * y 1 := by
      simp [diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two,r]
    intro i
    fin_cases i
    · change ‖((diag2 r.val r.property.ne').val *ᵥ (u.val *ᵥ w)) 0‖ < δ
      rwa [hD0,hu0,mul_zero,norm_zero]
    · have hsmall : ‖a * w 1‖ < δ := by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos ha]
        change (δ/2) / |w 1| * |w 1| < δ
        rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hw)]
        linarith
      change ‖((diag2 r.val r.property.ne').val *ᵥ (u.val *ᵥ w)) 1‖ < δ
      rwa [hD1,hu1]
  · intro i
    have hi : ‖g.2 i k‖ ≤ C := by
      fin_cases i
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    rw [hvecP,norm_mul,Padic.norm_p_pow]
    refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans_lt ?_
    rwa [mul_comm,← lt_div_iff₀ hC]

/-- Every orbit under the upper triangular real subgroup reaches outside
any given compact set of the arithmetic quotient. -/
theorem upper_diagonal_orbit_escapes_compact (p : ℕ) [Fact p.Prime]
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (x : SliceQuotient p) :
    ∃ (r : {s : ℝ // 0 < s}) (s : ℝ), realDiagonalAction p r (upperUnipotent p s • x) ∉ K := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨δ,hδ,hBound⟩ := compact_noShortPairedVector p hK
  obtain ⟨r,s,hShort⟩ := exists_short_after_upper_diagonal p g δ hδ
  refine ⟨r,s,fun h => hShort (hBound _ ?_)⟩
  change QuotientGroup.mk ((((diag2 r.val r.property.ne',1) : Ambient p) *
    upperUnipotent p s) * g) ∈ K
  change QuotientGroup.mk (((diag2 r.val r.property.ne',1) : Ambient p) *
    (upperUnipotent p s * g)) ∈ K at h
  rwa [mul_assoc]

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace (SliceQuotient p)]


variable [BorelSpace (SliceQuotient p)]


end Bugeaud

end

/- BugeaudHorocycleCharts -/
section

/- Product charts for upper horocycles on the arithmetic quotient. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups

/-- The entries of the second row in the chart where its right entry is nonzero. -/
abbrev HorocycleTransverse := ℝ × {d : ℝ // d ≠ 0}

private abbrev HorocycleBigCell := {g : SL(2,ℝ) // g 1 1 ≠ 0}

private theorem continuous_sl2_entry (i j : Fin 2) : Continuous (fun g : SL(2,ℝ) => g i j) :=
  (_root_.continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)

private theorem isOpen_horocycleBigCell : IsOpen {g : SL(2,ℝ) | g 1 1 ≠ 0} :=
  isOpen_compl_singleton.preimage (continuous_sl2_entry 1 1)

/-- Horocycle matrix with second-row entries `z` and longitudinal coordinate `t`. -/
noncomputable def horocycleMatrix (z : HorocycleTransverse) (t : ℝ) : SL(2,ℝ) :=
  ⟨!![(z.2 : ℝ)⁻¹ + t*z.1,t*z.2.val;z.1,z.2.val],by
    rw [Matrix.det_fin_two_of,add_mul,inv_mul_cancel₀ z.2.property]
    ring⟩

@[simp] private theorem horocycleMatrix_entry11 (z : HorocycleTransverse) (t : ℝ) :
    horocycleMatrix z t 1 1 = z.2.val := rfl

private noncomputable def matrixCoordinates (g : HorocycleBigCell) : HorocycleTransverse × ℝ :=
  ((g.val 1 0,⟨g.val 1 1,g.property⟩),g.val 0 1 / g.val 1 1)

private noncomputable def decodeCoordinates (q : HorocycleTransverse × ℝ) : HorocycleBigCell :=
  ⟨horocycleMatrix q.1 q.2,by simpa only [horocycleMatrix_entry11] using q.1.2.property⟩

private theorem horocycleMatrix_rightInverse : RightInverse matrixCoordinates decodeCoordinates := by
  intro g
  apply Subtype.ext
  apply Subtype.ext
  have hdet := Matrix.SpecialLinearGroup.det_coe g.val
  rw [Matrix.det_fin_two] at hdet
  change (g.val 0 0) * (g.val 1 1) - (g.val 0 1) * (g.val 1 0) = 1 at hdet
  have h₀₀ : (g.val 1 1)⁻¹ + g.val 0 1 / g.val 1 1 * g.val 1 0 = g.val 0 0 := by
    field_simp [g.property]
    linarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact div_mul_cancel₀ (g.val 0 1) g.property
  · rfl
  · rfl

private theorem horocycleMatrix_leftInverse : LeftInverse matrixCoordinates decodeCoordinates := by
  intro q
  rcases q with ⟨⟨c,⟨d,hd⟩⟩,t⟩
  apply Prod.ext
  · rfl
  · exact mul_div_cancel_right₀ t hd

/-- Product coordinates on the real group where the bottom right entry is nonzero. -/
noncomputable def realHorocycleChart : (HorocycleTransverse × ℝ) ≃ₜ HorocycleBigCell where
  toFun := decodeCoordinates
  invFun := matrixCoordinates
  left_inv := horocycleMatrix_leftInverse
  right_inv := horocycleMatrix_rightInverse
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).isEmbedding.isInducing.continuous_iff.mpr
    change Continuous fun q : HorocycleTransverse × ℝ =>
      (!![(q.1.2 : ℝ)⁻¹ + q.2*q.1.1,q.2*q.1.2.val;q.1.1,q.1.2.val] : Matrix (Fin 2) (Fin 2) ℝ)
    have hc : Continuous (fun q : HorocycleTransverse × ℝ => q.1.1) := continuous_fst.comp continuous_fst
    have hd : Continuous (fun q : HorocycleTransverse × ℝ => q.1.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hi : Continuous (fun q : HorocycleTransverse × ℝ => q.1.2.val⁻¹) :=
      hd.inv₀ (fun q => q.1.2.property)
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact hi.add (continuous_snd.mul hc)
    · exact continuous_snd.mul hd
    · exact hc
    · exact hd
  continuous_invFun := by
    have hc := (continuous_sl2_entry 1 0).comp (continuous_subtype_val : Continuous (Subtype.val : HorocycleBigCell → _))
    have hd := (continuous_sl2_entry 1 1).comp (continuous_subtype_val : Continuous (Subtype.val : HorocycleBigCell → _))
    have hb := (continuous_sl2_entry 0 1).comp (continuous_subtype_val : Continuous (Subtype.val : HorocycleBigCell → _))
    exact (hc.prodMk (hd.subtype_mk _)).prodMk (hb.div hd fun g => g.property)

/-- Upper unipotent multiplication changes precisely the horocycle parameter. -/
theorem transvection_mul_horocycleMatrix (z : HorocycleTransverse) (t a : ℝ) :
    transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one a * horocycleMatrix z t =
      horocycleMatrix z (t+a) := by
  apply Subtype.ext
  rw [coe_mul]
  change (transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one a).val *
    !![z.2.val⁻¹+t*z.1,t*z.2.val;z.1,z.2.val] =
      !![z.2.val⁻¹+(t+a)*z.1,(t+a)*z.2.val;z.1,z.2.val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Upper unipotent parameters act continuously. -/
theorem continuous_upperUnipotent (p : ℕ) [Fact p.Prime] : Continuous (upperUnipotent p) := by
  apply Continuous.prodMk _ continuous_const
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_matrix fun i j => ?_
  change Continuous fun c : ℝ => (Matrix.transvection (0 : Fin 2) 1 c) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection,Matrix.single] <;> fun_prop

/-- The arithmetic upper horocycle action is jointly continuous. -/
theorem continuous_upperUnipotent_action (p : ℕ) [Fact p.Prime] :
    Continuous (fun q : SliceQuotient p × ℝ => upperUnipotent p q.2 • q.1) :=
  ((continuous_upperUnipotent p).comp continuous_snd).smul continuous_fst

variable (p : ℕ) [Fact p.Prime]

/-- The transverse coordinates include all (p\)-adic directions. -/
abbrev ArithmeticHorocycleTransverse := HorocycleTransverse × SL(2,ℚ_[p])

private def horocycleCoordinateReorder : (ArithmeticHorocycleTransverse p × ℝ) ≃ₜ
    ((HorocycleTransverse × ℝ) × SL(2,ℚ_[p])) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)
  continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)

/-- The upper-horocycle chart before projecting to the quotient. -/
noncomputable def horocycleChartElement (q : ArithmeticHorocycleTransverse p × ℝ) : Ambient p :=
  (horocycleMatrix q.1.1 q.2,q.1.2)

theorem isOpenEmbedding_horocycleChartElement : IsOpenEmbedding (horocycleChartElement p) := by
  have h : IsOpenEmbedding (fun q : HorocycleTransverse × ℝ => horocycleMatrix q.1 q.2) :=
    isOpen_horocycleBigCell.isOpenEmbedding_subtypeVal.comp realHorocycleChart.isOpenEmbedding
  exact (h.prodMap (Homeomorph.refl SL(2,ℚ_[p])).isOpenEmbedding).comp (horocycleCoordinateReorder p).isOpenEmbedding

private theorem exists_quotient_injective_open_neighborhood_of_isolation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) {O : Set G} (hO : IsOpen O) (hOne : 1 ∈ O)
    (hIso : ∀ a ∈ O, a ∈ Γ → a = 1) (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ InjOn (QuotientGroup.mk : G → G ⧸ Γ) U := by
  let r (q : G × G) := q.1⁻¹*q.2
  have hr : Continuous r := continuous_fst.inv.mul continuous_snd
  have h : r ⁻¹' O ∈ 𝓝 (g,g) := hr.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (show r (g,g) ∈ O by simpa [r] using hOne))
  rw [nhds_prod_eq,mem_prod_self_iff] at h
  obtain ⟨W,hW,hsub⟩ := h
  obtain ⟨U,hUW,hU,hUg⟩ := mem_nhds_iff.mp hW
  refine ⟨U,hU,hUg,fun x hx y hy he => ?_⟩
  have hMem : (x,y) ∈ r ⁻¹' O := hsub ⟨hUW hx,hUW hy⟩
  change x⁻¹*y ∈ O at hMem
  exact eq_of_inv_mul_eq_one (hIso _ hMem (QuotientGroup.eq.mp he))

/-- The arithmetic quotient map is injective on some open neighborhood of
any specified matrix pair. -/
theorem exists_quotient_injective_open_neighborhood (g : Ambient p) :
    ∃ U : Set (Ambient p), IsOpen U ∧ g ∈ U ∧
      InjOn (QuotientGroup.mk : Ambient p → SliceQuotient p) U := by
  obtain ⟨O,hO,hOne,hIso⟩ := diagonal_identity_neighborhood p
  exact exists_quotient_injective_open_neighborhood_of_isolation (diagonal p).range hO hOne hIso g

/-- Horocycle coordinates translated to a specified center on the quotient. -/
noncomputable def arithmeticHorocycleChart (g : Ambient p)
    (q : ArithmeticHorocycleTransverse p × ℝ) : SliceQuotient p :=
  QuotientGroup.mk (horocycleChartElement p q * g)

theorem continuous_arithmeticHorocycleChart (g : Ambient p) : Continuous (arithmeticHorocycleChart p g) :=
  QuotientGroup.continuous_mk.comp
    ((isOpenEmbedding_horocycleChartElement p).continuous.mul continuous_const)

theorem arithmeticHorocycleChart_translate (g : Ambient p) (z : ArithmeticHorocycleTransverse p)
    (t a : ℝ) : upperUnipotent p a • arithmeticHorocycleChart p g (z,t) =
      arithmeticHorocycleChart p g (z,t+a) := by
  change QuotientGroup.mk (upperUnipotent p a * (horocycleChartElement p (z,t) * g)) = _
  rw [← mul_assoc]
  have h : upperUnipotent p a * horocycleChartElement p (z,t) = horocycleChartElement p (z,t+a) := by
    apply Prod.ext
    · exact transvection_mul_horocycleMatrix z.1 t a
    · change 1 * z.2 = z.2
      exact one_mul _
  rw [h]
  rfl

private noncomputable def centralTransverse : ArithmeticHorocycleTransverse p := ((0,⟨1,one_ne_zero⟩),1)

private theorem horocycleChartElement_center : horocycleChartElement p (centralTransverse p,0) = 1 := by
  apply Prod.ext
  · apply Subtype.ext
    change !![((1 : ℝ)⁻¹+0*0),0*1;0,1] = (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.one_fin_two]
    simp
  · rfl

theorem arithmeticHorocycleChart_center_mem (g : Ambient p)
    (U : Set (ArithmeticHorocycleTransverse p)) (I : Set ℝ)
    (hU : centralTransverse p ∈ U) (hI : 0 ∈ I) :
    QuotientGroup.mk g ∈ range (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val) := by
  refine ⟨⟨(centralTransverse p,0),hU,hI⟩,?_⟩
  change QuotientGroup.mk (horocycleChartElement p (centralTransverse p,0) * g) = _
  rw [horocycleChartElement_center,one_mul]

/-- Each arithmetic coset has an open flow box in which upper-horocycle
translation acts by addition of the real coordinate. -/
theorem exists_arithmeticHorocycle_flowbox (g : Ambient p) :
    ∃ (U : Set (ArithmeticHorocycleTransverse p)) (I : Set ℝ),
      IsOpen U ∧ IsOpen I ∧ centralTransverse p ∈ U ∧ 0 ∈ I ∧
      IsOpenEmbedding (fun q : (U ×ˢ I : Set (ArithmeticHorocycleTransverse p × ℝ)) =>
        arithmeticHorocycleChart p g q.val) := by
  obtain ⟨W,hW,hg,hInj⟩ := exists_quotient_injective_open_neighborhood p g
  let H (q : ArithmeticHorocycleTransverse p × ℝ) := horocycleChartElement p q * g
  have hH : IsOpenEmbedding H := (Homeomorph.mulRight g).isOpenEmbedding.comp
    (isOpenEmbedding_horocycleChartElement p)
  have hc : H (centralTransverse p,0) = g := by
    change horocycleChartElement p (centralTransverse p,0) * g = g
    rw [horocycleChartElement_center,one_mul]
  have hN : H ⁻¹' W ∈ 𝓝 (centralTransverse p,0) :=
    hH.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds (hc.symm ▸ hg))
  rw [nhds_prod_eq,mem_prod_iff] at hN
  obtain ⟨A,hA,B,hB,hAB⟩ := hN
  obtain ⟨U,hUA,hU,hu⟩ := mem_nhds_iff.mp hA
  obtain ⟨I,hIB,hI,hi⟩ := mem_nhds_iff.mp hB
  let j : (U ×ˢ I : Set (ArithmeticHorocycleTransverse p × ℝ)) → _ := Subtype.val
  have hj : IsOpenEmbedding j := (hU.prod hI).isOpenEmbedding_subtypeVal
  have hmap (q : U ×ˢ I) : H (j q) ∈ W := hAB ⟨hUA q.property.1,hIB q.property.2⟩
  refine ⟨U,I,hU,hI,hu,hi, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact QuotientGroup.continuous_mk.comp (hH.continuous.comp hj.continuous)
  · intro x y he
    exact hj.injective (hH.injective (hInj (hmap x) (hmap y) he))
  · exact QuotientGroup.isOpenMap_coe.comp (hH.isOpenMap.comp hj.isOpenMap)

end Bugeaud

end

/- BugeaudArithmeticDisplacement -/
section

/- Uniform small displacement and finite measurable coding on compact
sets of the arithmetic quotient. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable (p : ℕ) [Fact p.Prime]

/-- The ambient product of special linear groups is locally compact. -/
theorem ambient_locallyCompactSpace : LocallyCompactSpace (Ambient p) := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[p]))
  have : LocallyCompactSpace SL(2,ℝ) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).locallyCompactSpace
  have : LocallyCompactSpace SL(2,ℚ_[p]) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p])).locallyCompactSpace
  exact inferInstanceAs (LocallyCompactSpace (SL(2,ℝ) × SL(2,ℚ_[p])))


variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]

/-- A finite measurable label can ensure that any two points in the
same label cell of a compact set differ by an element of an arbitrary
identity neighborhood. -/
theorem exists_finite_small_displacement_labels
    {K : Set (SliceQuotient p)} (hK : IsCompact K)
    {U : Set (Ambient p)} (hU : IsOpen U) (hOne : 1 ∈ U) :
    ∃ (m : ℕ) (label : SliceQuotient p → Fin m → Bool), Measurable label ∧
      ∀ x ∈ K, ∀ y ∈ K, label x = label y → ∃ a ∈ U, y = a • x := by
  classical
  let π : Ambient p → SliceQuotient p := QuotientGroup.mk
  have hπ : IsOpenMap π := QuotientGroup.isOpenMap_coe
  let M (q : Ambient p × Ambient p) := q.1*q.2⁻¹
  have hM : Continuous M := continuous_fst.mul continuous_snd.inv
  have hN : M ⁻¹' U ∈ 𝓝 ((1 : Ambient p),1) :=
    (hU.preimage hM).mem_nhds (show M (1,1) ∈ U by simpa [M] using hOne)
  rw [nhds_prod_eq,mem_prod_self_iff] at hN
  obtain ⟨W₀,hW₀,hWW₀⟩ := hN
  obtain ⟨W,hWW,hW,hW₁⟩ := mem_nhds_iff.mp hW₀
  have hPair (a b : Ambient p) (ha : a ∈ W) (hb : b ∈ W) : a*b⁻¹ ∈ U :=
    hWW₀ (show (a,b) ∈ W₀ ×ˢ W₀ from ⟨hWW ha,hWW hb⟩)
  let V (g : Ambient p) := π '' ((fun w : Ambient p => w*g) '' W)
  have hV (g : Ambient p) : IsOpen (V g) :=
    hπ _ ((Homeomorph.mulRight g).isOpenMap _ hW)
  have hCover : K ⊆ ⋃ g, V g := by
    intro x _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact mem_iUnion.mpr ⟨g,g,⟨1,hW₁,one_mul _⟩,rfl⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover V hV hCover
  let m := Fintype.card (↥J)
  let e : ↥J ≃ Fin m := Fintype.equivFin _
  let O (i : Fin m) := V (e.symm i).val
  let label (x : SliceQuotient p) (i : Fin m) : Bool := if x ∈ O i then true else false
  have hLabel : Measurable label := by
    apply measurable_pi_lambda
    intro i
    exact Measurable.ite (hV _).measurableSet measurable_const measurable_const
  refine ⟨m,label,hLabel,?_⟩
  intro x hx y _ hEq
  obtain ⟨g,hg,hxg⟩ := mem_iUnion₂.mp (hJ hx)
  let i := e ⟨g,hg⟩
  have hO : O i = V g := by simp [O,i]
  have hxO : x ∈ O i := hO.symm ▸ hxg
  have hTrue : label x i = true := if_pos hxO
  have hyO : y ∈ O i := by
    by_contra hyn
    have H := congrFun hEq i
    rw [hTrue,show label y i = false from if_neg hyn] at H
    contradiction
  rw [hO] at hyO
  obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := hxg
  obtain ⟨_,⟨b,hb,rfl⟩,rfl⟩ := hyO
  refine ⟨b*a⁻¹,hPair b a hb ha,?_⟩
  change π (b*g) = π ((b*a⁻¹)*(a*g))
  rw [mul_assoc,inv_mul_cancel_left]

end Bugeaud

end

/- BugeaudEntropyBlocking -/
section

/- Blocking a subadditive array of orbit entropies at every possible
offset gives the sliding-window estimate in the variational principle. -/

namespace Bugeaud

open Finset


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


end Bugeaud

end

/- BugeaudConjugationTracking -/
section

/- A sequence of relative displacements stays small if each step either
has a small local lift or belongs to the compact set where transverse
closeness determines longitudinal closeness. -/

namespace Bugeaud

open BugeaudCompactTrapping
open Filter Function Set Topology

theorem exists_identity_neighborhoods_for_conjugation_tracking
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : Subgroup G) {K : Set (G ⧸ Γ)} (hK : IsCompact K)
    {S : Set G} (hS : IsOpen S) (hOne : 1 ∈ S) (hΓ : ∀ a ∈ S, a ∈ Γ → a = 1)
    (a : G) {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ (H V : Set G), IsCompact H ∧ H ∈ 𝓝 (1 : G) ∧ IsOpen V ∧ 1 ∈ V ∧ V ⊆ O ∧
      (∀ v ∈ V, a*v*a⁻¹ ∈ H) ∧
      ∀ x ∈ K, ∀ b ∈ H, ∀ w ∈ V, b • x = w • x → b = w := by
  obtain ⟨W,hW,hstab⟩ := compact_uniform_stabilizer Γ hK hS hOne hΓ
  let d (z : G × G) := z.1⁻¹*z.2
  have hd : Continuous d := continuous_fst.inv.mul continuous_snd
  have hdW : d ⁻¹' W ∈ 𝓝 ((1 : G),(1 : G)) :=
    hd.continuousAt.preimage_mem_nhds (by simpa [d] using hW)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := mem_nhds_prod_iff.mp hdW
  obtain ⟨Q₀,hQ₀Q,hQ₀,hQ₀one⟩ := mem_nhds_iff.mp hQ
  obtain ⟨H,hH,hHone,hHQ₀⟩ := exists_compact_subset hQ₀ hQ₀one
  have hHnhds : H ∈ 𝓝 (1 : G) := mem_interior_iff_mem_nhds.mp hHone
  let c (v : G) := a*v*a⁻¹
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  have hcH : c ⁻¹' H ∈ 𝓝 (1 : G) :=
    hc.continuousAt.preimage_mem_nhds (by simpa [c] using hHnhds)
  obtain ⟨V,hVsub,hVO,hVone⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hP hcH) hO)
  refine ⟨H,V,hH,hHnhds,hVO,hVone,fun _ hv => (hVsub hv).2,
    fun _ hv => (hVsub hv).1.2,?_⟩
  intro x hx b hb w hw he
  have hwd : w⁻¹*b ∈ W := @hPQ (w,b) ⟨(hVsub hw).1.1,hQ₀Q (hHQ₀ hb)⟩
  have hwFix : (w⁻¹*b) • x = x := by rw [mul_smul,he,inv_smul_smul]
  have hwOne := hstab x hx (w⁻¹*b) hwd hwFix
  exact (inv_mul_eq_one.mp hwOne).symm

theorem conjugate_displacements_stay_small {G X : Type*} [Group G] [MulAction G X]
    (a : G) (K : Set X) (H V : Set G)
    (hStep : ∀ v ∈ V, a*v*a⁻¹ ∈ H)
    (hUnique : ∀ x ∈ K, ∀ b ∈ H, ∀ w ∈ V, b • x = w • x → b = w)
    (x y : X) (v : G) (hv : v ∈ V) (hxy : v • x = y) (n : ℕ)
    (hOrbit : ∀ j ≤ n, a^j • x ∈ K)
    (hAssistance : ∀ j ≤ n,
      (∃ w ∈ V, w • (a^j • x) = a^j • y) ∨
        (a^j*v*(a^j)⁻¹ ∈ H → a^j*v*(a^j)⁻¹ ∈ V)) :
    ∀ j ≤ n, a^j*v*(a^j)⁻¹ ∈ V ∧ (a^j*v*(a^j)⁻¹) • (a^j • x) = a^j • y := by
  have hTranslate (j : ℕ) : (a^j*v*(a^j)⁻¹) • (a^j • x) = a^j • y := by
    rw [← mul_smul,inv_mul_cancel_right,mul_smul,hxy]
  intro j hj
  refine ⟨?_,hTranslate j⟩
  induction j with
  | zero => simpa only [pow_zero,one_mul,inv_one,mul_one] using hv
  | succ j ih =>
    have hRewrite : a^(j+1)*v*(a^(j+1))⁻¹ =
        a * (a^j*v*(a^j)⁻¹) * a⁻¹ := by rw [pow_succ']; group
    have hIn : a^(j+1)*v*(a^(j+1))⁻¹ ∈ H := by
      rw [hRewrite]
      exact hStep _ (ih (Nat.le_of_succ_le hj))
    rcases hAssistance (j+1) hj with ⟨w,hw,hwy⟩ | hReset
    · have hEq := hUnique _ (hOrbit (j+1) hj) _ hIn w hw ((hTranslate (j+1)).trans hwy.symm)
      exact hEq ▸ hw
    · exact hReset hIn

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


end Bugeaud

end

/- BugeaudCompactResetEntropy -/
section

/- Resetting longitudinal displacement on a compact set of arbitrarily
large measure gives finite orbit codes with arbitrarily small entropy. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]

private theorem exists_small_displacement_fin_label
    {K : Set (SliceQuotient p)} (hK : IsCompact K)
    {V : Set (Ambient p)} (hV : IsOpen V) (hVone : 1 ∈ V) :
    ∃ (m : ℕ) (b : K → Fin m), (∀ i, MeasurableSet (b ⁻¹' {i})) ∧
      ∀ x y, b x = b y → ∃ v ∈ V, v • (x : SliceQuotient p) = (y : SliceQuotient p) := by
  obtain ⟨n,L,hL,hNear⟩ := exists_finite_small_displacement_labels p hK hV hVone
  let e := Fintype.equivFin (Fin n → Bool)
  let b (x : K) := e (L x)
  refine ⟨_,b,fun i => ?_,fun x y hxy => ?_⟩
  · have hEq : b ⁻¹' {i} = (fun x : K => L x) ⁻¹' {e.symm i} := by
      ext x
      change e (L x) = i ↔ L x = e.symm i
      exact ⟨fun h => by rw [← h,e.symm_apply_apply],
        fun h => (congrArg e h).trans (e.apply_symm_apply i)⟩
    rw [hEq]
    exact (hL.comp measurable_subtype_coe) (measurableSet_singleton _)
  · obtain ⟨v,hv,he⟩ := hNear x x.property y y.property (e.injective hxy)
    exact ⟨v,hv,he.symm⟩

/-- Local lifting and a single-step compact reset criterion imply zero
entropy whenever its compact good sets can have arbitrarily large measure. -/
theorem measureEntropy_eq_zero_of_compact_displacement_resets
    {K : Set (SliceQuotient p)} (hK : IsCompact K)
    (D : MetricSpace K)
    (hD : D.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace K))
    [BorelSpace K] (a : Ambient p)
    (f : C(K,K)) (μ : ProbabilityMeasure K) (hμ : MeasurePreserving f (μ : Measure K) μ)
    (hIter : ∀ (n : ℕ) (x : K), ((f^[n]) x).val = a^n • x.val)
    (P : SliceQuotient p → Prop)
    (hLarge : ∀ τ > 0, ∃ L : Set (SliceQuotient p), IsCompact L ∧
      (∀ x ∈ L, P x) ∧ (μ : Measure K) (Subtype.val ⁻¹' L)ᶜ < ENNReal.ofReal τ)
    (hReset : ∀ L : Set (SliceQuotient p), IsCompact L → (∀ x ∈ L, P x) →
      ∀ H V : Set (Ambient p), IsCompact H → IsOpen V → (1 : Ambient p) ∈ V →
        ∃ U : Set (Ambient p), IsOpen U ∧ 1 ∈ U ∧
          ∀ v ∈ U, ∀ j : ℕ, let w := a^j*v*(a^j)⁻¹
            ∀ x ∈ L, w • x ∈ L → w ∈ H → w ∈ V) :
    measureEntropy f μ = 0 := by
  let : MetricSpace K := D.replaceTopology hD.symm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : LocallyCompactSpace (Ambient p) := ambient_locallyCompactSpace p
  let : T2Space (SliceQuotient p) := sliceQuotient_t2Space p
  apply measureEntropy_eq_zero_of_finite_orbit_codes f μ hμ
  intro δ hδ η hη
  obtain ⟨O,hO,hOone,hClose⟩ := small_smul_moves_close (G := Ambient p) hK D hD hδ
  obtain ⟨S,hS,hSone,hΓ⟩ := diagonal_identity_neighborhood p
  obtain ⟨H,V,hH,_,hV,hVone,hVO,hStep,hUnique⟩ :=
    exists_identity_neighborhoods_for_conjugation_tracking (diagonal p).range hK
      hS hSone hΓ a (hO.mem_nhds hOone)
  obtain ⟨m,q,hq,hBad⟩ := exists_small_displacement_fin_label p hK hV hVone
  let Q (i : Fin m) : Set K := q ⁻¹' {i}
  have hQ (x : K) : ∃! i, x ∈ Q i := ⟨q x,rfl,fun _ hi => hi.symm⟩
  obtain ⟨τ,hτ,hSparse⟩ := exists_sparse_partition_label μ Q hQ hq η hη
  obtain ⟨L,hL,hP,hMass⟩ := hLarge τ hτ
  let G : Set K := Subtype.val ⁻¹' L
  have hG : MeasurableSet G := measurable_subtype_coe hL.isClosed.measurableSet
  obtain ⟨b,hb,hbη,hBranch⟩ := hSparse hG hMass
  obtain ⟨U,hU,hUone,hResetU⟩ := hReset L hL hP H V hH hV hVone
  obtain ⟨k,c,hc,hInit⟩ := exists_small_displacement_fin_label p hK
    (hV.inter hU) ⟨hVone,hUone⟩
  refine ⟨k,m+1,c,b,hc,hb,hbη,?_⟩
  intro n x y hxy heq
  obtain ⟨v,hv,hvxy⟩ := hInit x y hxy
  have hOrbit (j : ℕ) (_hj : j ≤ n) : a^j • x.val ∈ K :=
    hIter j x ▸ ((f^[j]) x).property
  have hAssist (j : ℕ) (hj : j ≤ n) :
      (∃ w ∈ V, w • (a^j • x.val) = a^j • y.val) ∨
        (a^j*v*(a^j)⁻¹ ∈ H → a^j*v*(a^j)⁻¹ ∈ V) := by
    rcases hBranch ((f^[j]) x) ((f^[j]) y) (heq j hj) with ⟨hx,hy⟩ | ⟨i,hxi,hyi⟩
    · right
      intro hw
      let w := a^j*v*(a^j)⁻¹
      have hxyj : w • (a^j • x.val) = a^j • y.val := by
        change (a^j*v*(a^j)⁻¹) • (a^j • x.val) = a^j • y.val
        rw [← mul_smul,inv_mul_cancel_right,mul_smul,hvxy]
      apply hResetU v hv.2 j (a^j • x.val) (hIter j x ▸ hx) _ hw
      rw [hxyj,← hIter]
      exact hy
    · left
      obtain ⟨w,hw,he⟩ := hBad ((f^[j]) x) ((f^[j]) y) (hxi.trans hyi.symm)
      exact ⟨w,hw,by simpa only [hIter] using he⟩
  have hTrack := conjugate_displacements_stay_small a K H V hStep hUnique x.val y.val v hv.1
    hvxy n hOrbit hAssist
  intro j hj
  obtain ⟨hw,he⟩ := hTrack j hj
  apply hClose _ (hVO hw) ((f^[j]) x) ((f^[j]) y)
  simpa only [hIter] using he

end Bugeaud

end

/- BugeaudLocalLeafMeasures -/
section

/- Local conditional measures in transverse and horocycle coordinates.
These are centered at the distinguished point of the plaque. -/

namespace Bugeaud

open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z]

/-- The probability in the longitudinal coordinate given the transverse
coordinate in a flow box. -/
noncomputable def horizontalLeafKernel (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] : Kernel Z ℝ :=
  condDistrib Prod.snd Prod.fst ν

instance (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] : IsMarkovKernel (horizontalLeafKernel ν) := by
  unfold horizontalLeafKernel
  infer_instance

theorem horizontalLeafKernel_disintegrates (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] :
    (ν.map Prod.fst) ⊗ₘ horizontalLeafKernel ν = ν := by
  have h := compProd_map_condDistrib (mβ := ‹MeasurableSpace Z›) (X := (Prod.fst : Z × ℝ → Z)) (μ := ν)
    (Y := (Prod.snd : Z × ℝ → ℝ)) measurable_snd.aemeasurable
  change (ν.map Prod.fst) ⊗ₘ horizontalLeafKernel ν = ν.map id at h
  rwa [Measure.map_id] at h

/-- The coordinate of a point on the same plaque relative to (t). -/
noncomputable def centeredHorizontalLeafMeasure (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν]
    (z : Z) (t : ℝ) : Measure ℝ :=
  (horizontalLeafKernel ν z).map (fun s => s-t)

instance (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (z : Z) (t : ℝ) :
    IsProbabilityMeasure (centeredHorizontalLeafMeasure ν z t) :=
  Measure.isProbabilityMeasure_map (measurable_id.sub_const t).aemeasurable

/-- Changing the base point of a plaque translates its centered
conditional law by the opposite longitudinal displacement. -/
theorem centeredHorizontalLeafMeasure_translate (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν]
    (z : Z) (t a : ℝ) : centeredHorizontalLeafMeasure ν z (t+a) =
      (centeredHorizontalLeafMeasure ν z t).map (fun s => s-a) := by
  unfold centeredHorizontalLeafMeasure
  have ha : Measurable (fun s : ℝ => s-a) := measurable_id.sub_const a
  have ht : Measurable (fun s : ℝ => s-t) := measurable_id.sub_const t
  rw [Measure.map_map ha ht]
  congr 1
  funext s
  simp only [comp_apply]
  ring


/-- A fixed affine change of the longitudinal chart coordinate pushes the
conditional kernels forward on almost every transverse fibre. -/
theorem horizontalLeafKernel_affine (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (a b : ℝ) :
    horizontalLeafKernel (ν.map (Prod.map id (fun s : ℝ => a*s+b))) =ᵐ[ν.map Prod.fst]
      (horizontalLeafKernel ν).map (fun s : ℝ => a*s+b) := by
  let f (s : ℝ) := a*s+b
  have hf : Measurable f := (measurable_id.const_mul a).add_const b
  let F : Z × ℝ → Z × ℝ := Prod.map id f
  have hF : Measurable F := measurable_id.prodMap hf
  have h₁ := condDistrib_map (ν := ν) (f := F) (X := (Prod.fst : Z × ℝ → Z))
    (Y := (Prod.snd : Z × ℝ → ℝ)) measurable_fst.aemeasurable measurable_snd.aemeasurable
    hF.aemeasurable
  have h₂ := condDistrib_comp (mβ := ‹MeasurableSpace Z›) (μ := ν) (Prod.fst : Z × ℝ → Z)
    (Y := (Prod.snd : Z × ℝ → ℝ)) measurable_snd.aemeasurable hf
  exact h₁.trans h₂

/-- After centering, the affine chart change acts on local horocycle
measures by pure dilation. -/
theorem centeredHorizontalLeafMeasure_affine (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (a b : ℝ) :
    ∀ᵐ z ∂(ν.map Prod.fst), ∀ t : ℝ,
      centeredHorizontalLeafMeasure (ν.map (Prod.map id (fun s : ℝ => a*s+b))) z (a*t+b) =
        (centeredHorizontalLeafMeasure ν z t).map (fun s : ℝ => a*s) := by
  let f (s : ℝ) := a*s+b
  have hf : Measurable f := (measurable_id.const_mul a).add_const b
  filter_upwards [horizontalLeafKernel_affine ν a b] with z hz t
  unfold centeredHorizontalLeafMeasure
  have hC : Measurable (fun s : ℝ => s-(a*t+b)) := measurable_id.sub_const (a*t+b)
  have ht : Measurable (fun s : ℝ => s-t) := measurable_id.sub_const t
  have ha : Measurable (fun s : ℝ => a*s) := measurable_id.const_mul a
  rw [hz,Kernel.map_apply _ hf,Measure.map_map hC hf,Measure.map_map ha ht]
  congr 1
  funext s
  simp only [comp_apply]
  ring

/-- Embedding the transverse coordinate in a second measurable space
preserves the longitudinal conditional laws. -/
theorem horizontalLeafKernel_relabel_embedding {W : Type*} [MeasurableSpace W]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (e : Z → W) (he : MeasurableEmbedding e) :
    ∀ᵐ z ∂ν.map Prod.fst,
      horizontalLeafKernel (ν.map (Prod.map e id)) (e z) = horizontalLeafKernel ν z := by
  rcases isEmpty_or_nonempty Z with h | h
  · exact (ae_of_all _ fun z => isEmptyElim z)
  let ρ := ν.map Prod.fst
  let κ := horizontalLeafKernel ν
  let f : Z × ℝ → W × ℝ := Prod.map e id
  let ν' := ν.map f
  let η := κ.comap he.invFun he.measurable_invFun
  have hInv (z : Z) : he.invFun (e z) = z := he.leftInverse_invFun z
  have hf : Measurable f := he.measurable.prodMap measurable_id
  have hν' : ν'.map Prod.fst = ρ.map e := by
    change (ν.map f).map Prod.fst = (ν.map Prod.fst).map e
    rw [Measure.map_map measurable_fst hf,Measure.map_map he.measurable measurable_fst]
    rfl
  have hprod : ρ.map e ⊗ₘ η = ν' := by
    change ρ.map e ⊗ₘ η = ν.map f
    rw [← horizontalLeafKernel_disintegrates ν]
    ext A hA
    rw [Measure.compProd_apply hA,Measure.map_apply hf hA,Measure.compProd_apply (hf hA),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) he.measurable]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z => by
      change η (e z) (Prod.mk (e z) ⁻¹' A) = κ z (Prod.mk z ⁻¹' (f ⁻¹' A))
      simp only [η,Kernel.comap_apply,hInv]
      rfl
  have hComp : ρ.map e ⊗ₘ horizontalLeafKernel ν' = ρ.map e ⊗ₘ η := by
    rw [hprod,← hν']
    exact horizontalLeafKernel_disintegrates ν'
  have h := ae_of_ae_map he.measurable.aemeasurable (Kernel.ae_eq_of_compProd_eq hComp)
  filter_upwards [h] with z hz
  simpa only [η,Kernel.comap_apply,hInv] using hz

/-- Measurable transverse relabeling preserves the longitudinal laws. -/
theorem horizontalLeafKernel_relabel {W : Type*} [MeasurableSpace W]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (e : Z ≃ᵐ W) :
    ∀ᵐ z ∂ν.map Prod.fst,
      horizontalLeafKernel (ν.map (Prod.map e id)) (e z) = horizontalLeafKernel ν z :=
  horizontalLeafKernel_relabel_embedding ν e e.measurableEmbedding

theorem centeredHorizontalLeafMeasure_congr_measure {W : Type*} [MeasurableSpace W]
    {ν₁ ν₂ : Measure (W × ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (he : ν₁ = ν₂) (z : W) (t : ℝ) :
    centeredHorizontalLeafMeasure ν₁ z t = centeredHorizontalLeafMeasure ν₂ z t := by
  subst ν₂
  rfl

/-- Centered leaf measures transform by the longitudinal linear scale
after an affine change and a measurable transverse relabeling. -/
theorem centeredHorizontalLeafMeasure_relabel_affine {W : Type*} [MeasurableSpace W]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (e : Z ≃ᵐ W) (a b : ℝ) :
    ∀ᵐ z ∂ν.map Prod.fst, ∀ t : ℝ,
      centeredHorizontalLeafMeasure (ν.map (Prod.map e (fun s : ℝ => a*s+b))) (e z) (a*t+b) =
        (centeredHorizontalLeafMeasure ν z t).map (fun s : ℝ => a*s) := by
  let f (s : ℝ) := a*s+b
  have hf : Measurable f := (measurable_id.const_mul a).add_const b
  let F : Z × ℝ → Z × ℝ := Prod.map id f
  have hF : Measurable F := measurable_id.prodMap hf
  let ν' := ν.map F
  have hMargin : ν'.map Prod.fst = ν.map Prod.fst := by
    change (ν.map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    rfl
  have hMap : ν'.map (Prod.map e id) = ν.map (Prod.map e f) := by
    change (ν.map F).map (Prod.map e id) = _
    rw [Measure.map_map (e.measurable.prodMap measurable_id) hF]
    rfl
  have h := horizontalLeafKernel_relabel ν' e
  rw [hMargin] at h
  filter_upwards [h,centeredHorizontalLeafMeasure_affine ν a b] with z hz hz' t
  refine (centeredHorizontalLeafMeasure_congr_measure hMap.symm (e z) (a*t+b)).trans ?_
  change (horizontalLeafKernel (ν'.map (Prod.map e id)) (e z)).map (fun s => s-(a*t+b)) = _
  rw [hz]
  exact hz' t

end Bugeaud

end

/- BugeaudArithmeticLocalLeafMeasures -/
section

/- Local disintegration of an arithmetic probability in upper-horocycle
flow boxes. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal ProbabilityTheory

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- The measure on product coordinates obtained by restricting the
arithmetic measure to the image of the specified flow box. -/
noncomputable def arithmeticFlowboxMeasure (ν : Measure (SliceQuotient p))
    (g : Ambient p) (U : Set (ArithmeticHorocycleTransverse p)) (I : Set ℝ) :
    Measure (ArithmeticHorocycleTransverse p × ℝ) :=
  (ν.comap (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val)).map Subtype.val

instance (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] (g : Ambient p)
    (U : Set (ArithmeticHorocycleTransverse p)) (I : Set ℝ) :
    IsFiniteMeasure (arithmeticFlowboxMeasure p ν g U I) := by
  unfold arithmeticFlowboxMeasure
  infer_instance

theorem arithmeticFlowboxMeasure_push (ν : Measure (SliceQuotient p))
    (g : Ambient p) (U : Set (ArithmeticHorocycleTransverse p)) (I : Set ℝ)
    (hEmb : IsOpenEmbedding (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val)) :
    (arithmeticFlowboxMeasure p ν g U I).map (arithmeticHorocycleChart p g) =
      ν.restrict (range (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val)) := by
  have hM : Measurable (arithmeticHorocycleChart p g) :=
    (continuous_arithmeticHorocycleChart p g).measurable
  unfold arithmeticFlowboxMeasure
  rw [Measure.map_map hM measurable_subtype_coe]
  exact hEmb.measurableEmbedding.map_comap ν


end Bugeaud

end

/- BugeaudArithmeticLeafTransport -/
section

/- Transport of the product-coordinate measures under a conjugacy of
arithmetic horocycle flow boxes. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)]

/-- The arithmetic flow-box measure is transported by a measurable
coordinate change that conjugates a measure-preserving map of the quotient. -/
theorem arithmeticFlowboxMeasure_transport (ν : Measure (SliceQuotient p))
    (τ : SliceQuotient p ≃ᵐ SliceQuotient p) (hτ : MeasurePreserving τ ν ν)
    (g g' : Ambient p) (U U' : Set (ArithmeticHorocycleTransverse p)) (I I' : Set ℝ)
    (e : (ArithmeticHorocycleTransverse p × ℝ) ≃ᵐ (ArithmeticHorocycleTransverse p × ℝ))
    (hEmb : MeasurableEmbedding (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val))
    (hEmb' : MeasurableEmbedding (fun q : U' ×ˢ I' => arithmeticHorocycleChart p g' q.val))
    (hDom : e ⁻¹' (U' ×ˢ I') = U ×ˢ I)
    (hChart : ∀ q ∈ U ×ˢ I, τ (arithmeticHorocycleChart p g q) = arithmeticHorocycleChart p g' (e q)) :
    (arithmeticFlowboxMeasure p ν g U I).map e = arithmeticFlowboxMeasure p ν g' U' I' := by
  let j : (U ×ˢ I : Set (ArithmeticHorocycleTransverse p × ℝ)) → _ := Subtype.val
  let j' : (U' ×ˢ I' : Set (ArithmeticHorocycleTransverse p × ℝ)) → _ := Subtype.val
  let f (z : U ×ˢ I) := arithmeticHorocycleChart p g (j z)
  let f' (z : U' ×ˢ I') := arithmeticHorocycleChart p g' (j' z)
  ext A hA
  have hA₁ : MeasurableSet (j ⁻¹' (e ⁻¹' A)) := measurable_subtype_coe (e.measurable hA)
  have hA₂ : MeasurableSet (j' ⁻¹' A) := measurable_subtype_coe hA
  change ((ν.comap f).map j).map e A = (ν.comap f').map j' A
  rw [Measure.map_apply e.measurable hA,Measure.map_apply measurable_subtype_coe (e.measurable hA),
    Measure.map_apply measurable_subtype_coe hA,
    Measure.comap_apply f hEmb.injective hEmb.measurableSet_image' ν hA₁,
    Measure.comap_apply f' hEmb'.injective hEmb'.measurableSet_image' ν hA₂]
  have hSet : f' '' (j' ⁻¹' A) = τ '' (f '' (j ⁻¹' (e ⁻¹' A))) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hDomain : e.symm (j' q) ∈ U ×ˢ I := by
        rw [← hDom]
        simpa only [mem_preimage,e.apply_symm_apply] using q.property
      let a : U ×ˢ I := ⟨e.symm (j' q),hDomain⟩
      have ha : a ∈ j ⁻¹' (e ⁻¹' A) := by
        change e (e.symm (j' q)) ∈ A
        rwa [e.apply_symm_apply]
      refine ⟨f a,⟨a,ha,rfl⟩,?_⟩
      change τ (arithmeticHorocycleChart p g (e.symm (j' q))) = arithmeticHorocycleChart p g' (j' q)
      rw [hChart _ hDomain,e.apply_symm_apply]
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      have hDomain : e (j q) ∈ U' ×ˢ I' := by
        change j q ∈ e ⁻¹' (U' ×ˢ I')
        rw [hDom]
        exact q.property
      let a : U' ×ˢ I' := ⟨e (j q),hDomain⟩
      refine ⟨a,hq,?_⟩
      exact (hChart (j q) q.property).symm
  rw [hSet,τ.image_eq_preimage_symm]
  exact ((MeasurePreserving.symm τ hτ).measure_preimage (hEmb.measurableSet_image' hA₁).nullMeasurableSet).symm

end Bugeaud

end

/- BugeaudHorocycleNormalizer -/
section

/- Real diagonal and local-factor covariance in arithmetic horocycle charts. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups ENNReal

variable (p : ℕ) [Fact p.Prime]

/-- Conjugation of the local transverse directions by a real diagonal
matrix and an arbitrary element of the local factor. -/
noncomputable def horocycleTransverseNormalizer (a : ℝ) (ha : a ≠ 0)
    (b : SL(2,ℚ_[p])) : ArithmeticHorocycleTransverse p ≃ₜ ArithmeticHorocycleTransverse p :=
  ((Homeomorph.mulLeft₀ ((a^2)⁻¹) (inv_ne_zero (pow_ne_zero _ ha))).prodCongr
    (Homeomorph.refl {d : ℝ // d ≠ 0})).prodCongr
    ((Homeomorph.mulLeft b).trans (Homeomorph.mulRight b⁻¹))

private theorem diag_mul_horocycleMatrix (a : ℝ) (ha : a ≠ 0) (z : HorocycleTransverse) (t : ℝ) :
    diag2 a ha * horocycleMatrix z t =
      horocycleMatrix ((a^2)⁻¹*z.1,z.2) (a^2*t) * diag2 a ha := by
  apply Subtype.ext
  rw [coe_mul,coe_mul,diag2_coe']
  change !![a,0;0,a⁻¹] * !![z.2.val⁻¹+t*z.1,t*z.2.val;z.1,z.2.val] =
    !![z.2.val⁻¹+(a^2*t)*((a^2)⁻¹*z.1),(a^2*t)*z.2.val;(a^2)⁻¹*z.1,z.2.val] * !![a,0;0,a⁻¹]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [ha]

/-- A positive or negative nonzero real diagonal factor dilates the
longitudinal horocycle chart by the square of its first diagonal entry. -/
theorem arithmeticHorocycleChart_normalizer (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p]))
    (g : Ambient p) (z : ArithmeticHorocycleTransverse p) (t : ℝ) :
    ((diag2 a ha,b) : Ambient p) • arithmeticHorocycleChart p g (z,t) =
      arithmeticHorocycleChart p (((diag2 a ha,b) : Ambient p)*g)
        (horocycleTransverseNormalizer p a ha b z,a^2*t) := by
  let h : Ambient p := (diag2 a ha,b)
  let q := (horocycleTransverseNormalizer p a ha b z,a^2*t)
  have he : h * horocycleChartElement p (z,t) = horocycleChartElement p q * h := by
    apply Prod.ext
    · exact diag_mul_horocycleMatrix a ha z.1 t
    · change b*z.2 = ((b*z.2)*b⁻¹)*b
      rw [inv_mul_cancel_right]
  change QuotientGroup.mk (h * (horocycleChartElement p (z,t) * g)) =
    QuotientGroup.mk (horocycleChartElement p q * (h*g))
  rw [← mul_assoc,he,mul_assoc]

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- Local arithmetic leaf laws transform by dilation under an invariant
diagonal action. Pure (p)-adic translations are the case (a=1). -/
theorem arithmeticFlowboxLeaf_normalizer (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p]))
    (hν : MeasurePreserving (fun x : SliceQuotient p => ((diag2 a ha,b) : Ambient p) • x) ν ν)
    (g : Ambient p) (U U' : Set (ArithmeticHorocycleTransverse p)) (I I' : Set ℝ)
    (hEmb : IsOpenEmbedding (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val))
    (hEmb' : IsOpenEmbedding (fun q : U' ×ˢ I' =>
      arithmeticHorocycleChart p (((diag2 a ha,b) : Ambient p)*g) q.val))
    (hDom : (Prod.map (horocycleTransverseNormalizer p a ha b) (fun s : ℝ => a^2*s)) ⁻¹' (U' ×ˢ I') = U ×ˢ I) :
    let μ := arithmeticFlowboxMeasure p ν g U I
    let μ' := arithmeticFlowboxMeasure p ν (((diag2 a ha,b) : Ambient p)*g) U' I'
    ∀ᵐ z ∂μ.map Prod.fst, ∀ t : ℝ,
      centeredHorizontalLeafMeasure μ' (horocycleTransverseNormalizer p a ha b z) (a^2*t) =
        (centeredHorizontalLeafMeasure μ z t).map (fun s : ℝ => a^2*s) := by
  let h : Ambient p := (diag2 a ha,b)
  let F := horocycleTransverseNormalizer p a ha b
  let e := (F.prodCongr (Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha))).toMeasurableEquiv
  let τ : SliceQuotient p ≃ᵐ SliceQuotient p := (Homeomorph.smul h).toMeasurableEquiv
  let μ := arithmeticFlowboxMeasure p ν g U I
  let μ' := arithmeticFlowboxMeasure p ν (h*g) U' I'
  have hMap : μ.map e = μ' := arithmeticFlowboxMeasure_transport p ν τ hν g (h*g) U U' I I' e
    hEmb.measurableEmbedding hEmb'.measurableEmbedding hDom (fun q _ =>
      arithmeticHorocycleChart_normalizer p a ha b g q.1 q.2)
  have he := centeredHorizontalLeafMeasure_relabel_affine μ F.toMeasurableEquiv (a^2) 0
  filter_upwards [he] with z hz t
  have h' := hz t
  simp only [add_zero] at h'
  refine (centeredHorizontalLeafMeasure_congr_measure hMap.symm (F z) (a^2*t)).trans ?_
  exact h'

end Bugeaud

end

/- BugeaudCoreMeasureSupport -/
section

/-
A compact full-measure set for a cone-invariant probability contains
the entire forward cone orbit of almost every point.
-/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Matrix MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ENNReal


end Bugeaud

end

/- BugeaudGrowingHorocyclePlaques -/
section

/- Large actual horocycle plaques at almost every point of a compactly
supported cone-invariant probability. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ENNReal

variable (p : ℕ) [Fact p.Prime]

/-- An open product chart with space for horocycle displacement of
magnitude less than `r` from the distinguished point. -/
def HasHorocyclePlaqueWindow (r : ℝ) (x : SliceQuotient p) : Prop :=
  ∃ (g : Ambient p) (U : Set (ArithmeticHorocycleTransverse p)) (I : Set ℝ)
    (z : ArithmeticHorocycleTransverse p) (t : ℝ),
    IsOpen U ∧ IsOpen I ∧ z ∈ U ∧ t ∈ I ∧ Ioo (t-r) (t+r) ⊆ I ∧
      arithmeticHorocycleChart p g (z,t) = x ∧
      IsOpenEmbedding (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val)

/-- On a compact set the longitudinal room in some chart has a uniform
strictly positive lower bound. -/
theorem exists_uniform_horocyclePlaqueWindow {K : Set (SliceQuotient p)} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, HasHorocyclePlaqueWindow p r x := by
  classical
  have hBox (x : SliceQuotient p) : ∃ (g : Ambient p) (U : Set (ArithmeticHorocycleTransverse p))
      (I : Set ℝ) (s : ℝ), 0 < s ∧ IsOpen U ∧ IsOpen I ∧ Ioo (-s) s ⊆ I ∧
      x ∈ range (fun q : U ×ˢ Ioo (-s/2) (s/2) => arithmeticHorocycleChart p g q.val) ∧
      IsOpenEmbedding (fun q : U ×ˢ I => arithmeticHorocycleChart p g q.val) := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨U,I,hU,hI,hcent,hZero,hEmb⟩ := exists_arithmeticHorocycle_flowbox p g
    obtain ⟨s,hs,hSub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hZero)
    have hB : Ioo (-s) s ⊆ I := by
      intro t ht
      apply hSub
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt,mem_Ioo] using ht
    exact ⟨g,U,I,s,hs,hU,hI,hB,arithmeticHorocycleChart_center_mem p g U _ hcent
      ⟨by linarith,by linarith⟩,hEmb⟩
  choose g U I s hs hU hI hFull hCenter hEmb using hBox
  let V (x : SliceQuotient p) := range
    (fun q : U x ×ˢ Ioo (-(s x)/2) (s x/2) => arithmeticHorocycleChart p (g x) q.val)
  have hVO (x : SliceQuotient p) : IsOpen (V x) := by
    have hInc : U x ×ˢ Ioo (-(s x)/2) (s x/2) ⊆ U x ×ˢ I x := by
      intro q hq
      exact ⟨hq.1,hFull x ⟨by linarith [hq.2.1,hs x],by linarith [hq.2.2,hs x]⟩⟩
    have hRestr := (hEmb x).comp (Topology.IsOpenEmbedding.inclusion hInc
      (((hU x).prod isOpen_Ioo).preimage continuous_subtype_val))
    exact hRestr.isOpen_range
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover V hVO (fun x _ => mem_iUnion.mpr ⟨x,hCenter x⟩)
  have hsmall (F : Finset (SliceQuotient p)) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ F, r ≤ s y / 2 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert y F hy ih =>
      obtain ⟨r,hr,hbound⟩ := ih
      refine ⟨min r (s y/2),lt_min hr (by linarith [hs y]),fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound z hz)
  obtain ⟨r,hr,hsmall⟩ := hsmall F
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hF hx)
  obtain ⟨q,hq⟩ := hxy
  have hrY := hsmall y hy
  refine ⟨g y,U y,I y,q.val.1,q.val.2,hU y,hI y,q.property.1,?_,?_,hq,hEmb y⟩
  · exact hFull y ⟨by linarith [q.property.2.1,hs y],by linarith [q.property.2.2,hs y]⟩
  · intro t ht
    exact hFull y ⟨by linarith [q.property.2.1,ht.1],by linarith [q.property.2.2,ht.2]⟩

/-- Multiplication by a real diagonal element makes a chart window grow
by the square of its first diagonal entry. -/
theorem HasHorocyclePlaqueWindow.diagonal {r : ℝ} {x : SliceQuotient p}
    (hWindow : HasHorocyclePlaqueWindow p r x) (a : ℝ) (ha : a ≠ 0) :
    HasHorocyclePlaqueWindow p (a^2*r) (((diag2 a ha,1) : Ambient p) • x) := by
  obtain ⟨g,U,I,z,t,hU,hI,hz,ht,hWindow,hx,hEmb⟩ := hWindow
  let h : Ambient p := (diag2 a ha,1)
  let F := horocycleTransverseNormalizer p a ha 1
  let L := Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  let E := F.prodCongr L
  let U' := F '' U
  let I' := L '' I
  have he : E '' (U ×ˢ I) = U' ×ˢ I' := prodMap_image_prod _ _ _ _
  let e : (U ×ˢ I : Set (ArithmeticHorocycleTransverse p × ℝ)) ≃ₜ
      (U' ×ˢ I' : Set (ArithmeticHorocycleTransverse p × ℝ)) := (E.image _).trans (Homeomorph.setCongr he)
  have hEmb' : IsOpenEmbedding (fun q : U' ×ˢ I' => arithmeticHorocycleChart p (h*g) q.val) := by
    let f : (U' ×ˢ I' : Set (ArithmeticHorocycleTransverse p × ℝ)) → _ :=
      fun q => h • arithmeticHorocycleChart p g (e.symm q).val
    have hf : IsOpenEmbedding f := (Homeomorph.smul h).isOpenEmbedding.comp
      (hEmb.comp e.symm.isOpenEmbedding)
    have heq : f = fun q => arithmeticHorocycleChart p (h*g) q.val := by
      funext q
      have heq : E (e.symm q).val = q.val := by
        have he' := congrArg Subtype.val (e.apply_symm_apply q)
        exact he'
      change h • arithmeticHorocycleChart p g (e.symm q).val = _
      rw [← heq]
      exact arithmeticHorocycleChart_normalizer p a ha 1 g _ _
    rwa [heq] at hf
  have hsq : 0 < a^2 := sq_pos_of_ne_zero ha
  refine ⟨h*g,U',I',F z,a^2*t,F.isOpenMap _ hU,L.isOpenMap _ hI,
    ⟨z,hz,rfl⟩,⟨t,ht,rfl⟩,?_,?_,hEmb'⟩
  · intro u hu
    refine ⟨u / a^2,hWindow ⟨?_,?_⟩,?_⟩
    · apply (lt_div_iff₀ hsq).mpr
      linarith [hu.1]
    · apply (div_lt_iff₀ hsq).mpr
      linarith [hu.2]
    · change a^2*(u/a^2) = u
      field_simp
  · rw [← hx]
    exact (arithmeticHorocycleChart_normalizer p a ha 1 g z t).symm

/-- Almost every point of a compactly supported cone-invariant probability
has arithmetic horocycle flow boxes with arbitrarily large windows. -/
theorem ae_arbitrarily_large_horocyclePlaqueWindow
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∀ R : ℝ, HasHorocyclePlaqueWindow p R x := by
  let : T2Space (SliceQuotient p) := sliceQuotient_t2Space p
  let μ : Measure (SliceQuotient p) := ν
  obtain ⟨r,hr,hKWin⟩ := exists_uniform_horocyclePlaqueWindow p hK
  have hAeK : ∀ᵐ x ∂μ, x ∈ K := by
    apply mem_ae_iff.mpr
    change μ Kᶜ = 0
    rw [measure_compl hK.isClosed.measurableSet (measure_ne_top μ _),measure_univ,hνK,tsub_self]
  have hPres (n : ℕ) : MeasurePreserving (fun x : SliceQuotient p => realTime p n • x) μ μ :=
    realDiagonalInvariant_of_coneInvariant p ν hCone ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
  have hAll := ae_all_iff.2 (fun n : ℕ => (hPres n).quasiMeasurePreserving.tendsto_ae.eventually hAeK)
  filter_upwards [hAll] with x hx R
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (R/r))
  have hBig : R ≤ (Real.exp n)^2*r := by
    have hE : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    have hN : 1 ≤ (n : ℝ) := le_of_lt ((le_max_left _ _).trans_lt hn)
    have hR : R/r ≤ (Real.exp n)^2 :=
      (le_max_right _ _).trans (hn.le.trans (hE.trans (le_self_pow₀ (hN.trans hE) (by decide))))
    exact (div_le_iff₀ hr).mp hR
  have hW := (hKWin _ (hx n)).diagonal p (Real.exp n) (Real.exp_ne_zero _)
  have hId : ((diag2 (Real.exp n) (Real.exp_ne_zero _),1) : Ambient p) * realTime p n = 1 := by
    apply Prod.ext
    · exact diag2_mul_inv (Real.exp n) (Real.exp_ne_zero _)
    · exact one_mul _
  rw [← mul_smul,hId,one_smul] at hW
  obtain ⟨g,U,I,z,t,hU,hI,hz,ht,hw,hx,hEmb⟩ := hW
  refine ⟨g,U,I,z,t,hU,hI,hz,ht,?_,hx,hEmb⟩
  intro u hu
  exact hw ⟨by linarith [hu.1],by linarith [hu.2]⟩

end Bugeaud

end

/- BugeaudChartMeasureRestrictions -/
section

/- Pullback of a restricted arithmetic measure to measurable portions of
an embedded chart. -/

namespace Bugeaud

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]

/-- The measure on ambient chart coordinates obtained from an embedding
of a measurable part of the coordinate space. -/
noncomputable def embeddedCoordinateMeasure (ν : Measure X) (D : Set Q) (f : D → X) : Measure Q :=
  (ν.comap f).map Subtype.val

instance (ν : Measure X) [IsFiniteMeasure ν] (D : Set Q) (f : D → X) :
    IsFiniteMeasure (embeddedCoordinateMeasure ν D f) := by
  unfold embeddedCoordinateMeasure
  infer_instance

theorem embeddedCoordinateMeasure_apply (ν : Measure X) {D : Set Q} {f : D → X}
    (hf : MeasurableEmbedding f) {A : Set Q} (hA : MeasurableSet A) :
    embeddedCoordinateMeasure ν D f A = ν (f '' (Subtype.val ⁻¹' A)) := by
  unfold embeddedCoordinateMeasure
  rw [Measure.map_apply measurable_subtype_coe hA,
    Measure.comap_apply f hf.injective hf.measurableSet_image' ν (measurable_subtype_coe hA)]

theorem ae_mem_embeddedCoordinateMeasure (ν : Measure X) {D : Set Q} {f : D → X}
    (hD : MeasurableSet D) : ∀ᵐ q ∂(embeddedCoordinateMeasure ν D f), q ∈ D := by
  apply mem_ae_iff.mpr
  change embeddedCoordinateMeasure ν D f Dᶜ = 0
  unfold embeddedCoordinateMeasure
  rw [Measure.map_apply measurable_subtype_coe hD.compl]
  have he : (Subtype.val : D → Q) ⁻¹' Dᶜ = ∅ := by
    ext x
    exact iff_of_false (fun hx => hx x.property) (by simp)
  rw [he,measure_empty]


/-- A measurable embedding through which a portion of a chart factors
pulls that measure back to the smaller coordinate space. -/
theorem embeddedCoordinateMeasure_restrict_into {Q' : Type*} [MeasurableSpace Q']
    (ν : Measure X) {D A : Set Q} {f : D → X} (hf : MeasurableEmbedding f)
    (hA : MeasurableSet A) (j : Q' → Q) (hj : MeasurableEmbedding j) (hArange : A ⊆ range j)
    (hEmb : MeasurableEmbedding (fun q : (j ⁻¹' (A ∩ D) : Set Q') => f ⟨j q.val,q.property.2⟩)) :
    (embeddedCoordinateMeasure ν D f).restrict A =
      (embeddedCoordinateMeasure ν (j ⁻¹' (A ∩ D)) (fun q => f ⟨j q.val,q.property.2⟩)).map j := by
  ext S hS
  rw [Measure.restrict_apply hS,embeddedCoordinateMeasure_apply ν hf (hS.inter hA),
    Measure.map_apply hj.measurable hS,embeddedCoordinateMeasure_apply ν hEmb (hj.measurable hS)]
  congr 1
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨z,hz⟩ := hArange hq.2
    have hzA : z ∈ j ⁻¹' (A ∩ D) := by change j z ∈ A ∩ D; rw [hz]; exact ⟨hq.2,q.property⟩
    refine ⟨⟨z,hzA⟩,?_,?_⟩
    · change j z ∈ S
      rw [hz]
      exact hq.1
    · exact congrArg f (Subtype.ext hz)
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨j q.val,q.property.2⟩,⟨hq,q.property.1⟩,rfl⟩

/-- The chart isomorphism identifying two copies of the same ambient set
preserves their pulled-back coordinate measures. -/
theorem embeddedCoordinateMeasure_reparametrize {Q' : Type*} [MeasurableSpace Q']
    (ν : Measure X) {D : Set Q} {D' : Set Q'}
    {f : D → X} {f' : D' → X} (hf : MeasurableEmbedding f) (hf' : MeasurableEmbedding f')
    (e : Q ≃ᵐ Q') (hD : e ⁻¹' D' = D)
    (hAgree : ∀ (x : D) (y : D'), e x.val = y.val → f x = f' y) :
    (embeddedCoordinateMeasure ν D f).map e = embeddedCoordinateMeasure ν D' f' := by
  ext S hS
  rw [Measure.map_apply e.measurable hS,embeddedCoordinateMeasure_apply ν hf (e.measurable hS),
    embeddedCoordinateMeasure_apply ν hf' hS]
  congr 1
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    have he : e q.val ∈ D' := by
      change q.val ∈ e ⁻¹' D'
      rw [hD]
      exact q.property
    refine ⟨⟨e q.val,he⟩,hq,?_⟩
    exact (hAgree q ⟨e q.val,he⟩ rfl).symm
  · rintro ⟨q,hq,rfl⟩
    have he : e.symm q.val ∈ D := by
      rw [← hD]
      simpa only [mem_preimage,e.apply_symm_apply] using q.property
    have hq' : e.symm q.val ∈ e ⁻¹' S := by
      simpa only [mem_preimage,e.apply_symm_apply] using hq
    refine ⟨⟨e.symm q.val,he⟩,hq',?_⟩
    exact hAgree ⟨e.symm q.val,he⟩ q (e.apply_symm_apply q.val)

end Bugeaud

end

/- BugeaudHorocycleChartTransitions -/
section

/- Right changes of representative preserve the plaque foliation and
translate longitudinal coordinates by a continuous transverse offset. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix Set Topology
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable (p : ℕ) [Fact p.Prime]

private abbrev AmbientHorocycleCell := {g : Ambient p // g.1 1 1 ≠ 0}

private noncomputable def readHorocycleCoordinates (g : AmbientHorocycleCell p) :
    ArithmeticHorocycleTransverse p × ℝ :=
  let q := realHorocycleChart.symm ⟨g.val.1,g.property⟩
  ((q.1,g.val.2),q.2)

private theorem continuous_readHorocycleCoordinates : Continuous (readHorocycleCoordinates p) := by
  have h₁ : Continuous (fun g : AmbientHorocycleCell p =>
      realHorocycleChart.symm ⟨g.val.1,g.property⟩) :=
    realHorocycleChart.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  exact ((continuous_fst.comp h₁).prodMk (continuous_snd.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp h₁)

private theorem horocycleChartElement_read (g : AmbientHorocycleCell p) :
    horocycleChartElement p (readHorocycleCoordinates p g) = g.val := by
  refine Prod.ext ?_ rfl
  exact congrArg Subtype.val (realHorocycleChart.apply_symm_apply ⟨g.val.1,g.property⟩)

private theorem chartElement_bottom_right (q : ArithmeticHorocycleTransverse p × ℝ) :
    (horocycleChartElement p q).1 1 1 = q.1.1.2.val := rfl


private theorem horocycleChartElement_leftTranslate (z : ArithmeticHorocycleTransverse p)
    (t s : ℝ) : upperUnipotent p s * horocycleChartElement p (z,t) = horocycleChartElement p (z,t+s) := by
  apply Prod.ext
  · exact transvection_mul_horocycleMatrix z.1 t s
  · exact one_mul _

/-- The transverse points at which changing the right representative by
`h` has a nonzero bottom right real entry. -/
def horocycleRightDomain (h : Ambient p) : Set (ArithmeticHorocycleTransverse p) :=
  {z | (horocycleChartElement p (z,0) * h).1 1 1 ≠ 0}

/-- The nonzero bottom-right condition defines an open transverse domain. -/
theorem isOpen_horocycleRightDomain (h : Ambient p) : IsOpen (horocycleRightDomain p h) := by
  have hC : Continuous (fun z : ArithmeticHorocycleTransverse p =>
      (horocycleChartElement p (z,0)*h).1 1 1) := by
    have hC₁ : Continuous (fun z : ArithmeticHorocycleTransverse p => horocycleChartElement p (z,0)*h) :=
      ((isOpenEmbedding_horocycleChartElement p).continuous.comp
        (continuous_id.prodMk continuous_const)).mul continuous_const
    exact (_root_.continuous_apply 1).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ (continuous_fst.comp hC₁) 1)
  exact isOpen_compl_singleton.preimage hC

private noncomputable def readHorocycleRight (h : Ambient p) (z : horocycleRightDomain p h) :
    ArithmeticHorocycleTransverse p × ℝ :=
  readHorocycleCoordinates p ⟨horocycleChartElement p (z.val,0)*h,z.property⟩

private theorem readHorocycleRight_eq (h : Ambient p) (z : horocycleRightDomain p h) (t : ℝ) :
    horocycleChartElement p (z.val,t)*h =
      horocycleChartElement p ((readHorocycleRight p h z).1,t + (readHorocycleRight p h z).2) := by
  have hZero : horocycleChartElement p (readHorocycleRight p h z) =
      horocycleChartElement p (z.val,0)*h := horocycleChartElement_read p _
  have hMove : horocycleChartElement p (z.val,t) = upperUnipotent p t * horocycleChartElement p (z.val,0) := by
    rw [horocycleChartElement_leftTranslate,zero_add]
  rw [hMove,mul_assoc,← hZero,horocycleChartElement_leftTranslate,add_comm]

private theorem inverse_chartElement (h : Ambient p) (z : horocycleRightDomain p h) :
    horocycleChartElement p ((readHorocycleRight p h z).1,0) * h⁻¹ =
      horocycleChartElement p (z.val,-(readHorocycleRight p h z).2) := by
  have he := readHorocycleRight_eq p h z (-(readHorocycleRight p h z).2)
  rw [neg_add_cancel] at he
  calc
    _ = (horocycleChartElement p (z.val,-(readHorocycleRight p h z).2)*h)*h⁻¹ := by rw [he]
    _ = _ := mul_inv_cancel_right _ _

private theorem horocycleRightDomain_inverse (h : Ambient p) (z : horocycleRightDomain p h) :
    (readHorocycleRight p h z).1 ∈ horocycleRightDomain p h⁻¹ := by
  change (horocycleChartElement p ((readHorocycleRight p h z).1,0) * h⁻¹).1 1 1 ≠ 0
  rw [inverse_chartElement,chartElement_bottom_right]
  exact z.val.1.2.property

/-- The longitudinal translation offset in a right change of representative. -/
noncomputable def horocycleRightOffset (h : Ambient p) (z : horocycleRightDomain p h) : ℝ :=
  (readHorocycleRight p h z).2

/-- The transverse coordinate under a right change of representative. -/
noncomputable def horocycleRightTransverse (h : Ambient p) (z : horocycleRightDomain p h) :
    horocycleRightDomain p h⁻¹ :=
  ⟨(readHorocycleRight p h z).1,horocycleRightDomain_inverse p h z⟩

private theorem horocycleRightTransverse_inverse (h : Ambient p) (z : horocycleRightDomain p h) :
    (horocycleRightTransverse p h⁻¹ (horocycleRightTransverse p h z)).val = z.val := by
  let w := horocycleRightTransverse p h z
  have he : (readHorocycleRight p h⁻¹ w) = (z.val,-horocycleRightOffset p h z) := by
    apply (show Injective (horocycleChartElement p) from isOpenEmbedding_horocycleChartElement p |>.injective)
    rw [show horocycleChartElement p (readHorocycleRight p h⁻¹ w) =
      horocycleChartElement p (w.val,0)*h⁻¹ from horocycleChartElement_read p _]
    exact inverse_chartElement p h z
  exact congrArg Prod.fst he

private theorem horocycleRightTransverse_inverse_of_eq (h k : Ambient p) (hk : h⁻¹ = k)
    (z : horocycleRightDomain p h) :
    (horocycleRightTransverse p k ⟨(horocycleRightTransverse p h z).val,
      hk ▸ (horocycleRightTransverse p h z).property⟩).val = z.val := by
  subst k
  exact horocycleRightTransverse_inverse p h z

private theorem continuous_readHorocycleRight (h : Ambient p) : Continuous (readHorocycleRight p h) := by
  have hC : Continuous (fun z : horocycleRightDomain p h => horocycleChartElement p (z.val,0)*h) :=
    ((isOpenEmbedding_horocycleChartElement p).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).mul continuous_const
  exact (continuous_readHorocycleCoordinates p).comp (hC.subtype_mk _)

private noncomputable def horocycleRightTransverseInv (h : Ambient p)
    (z : horocycleRightDomain p h⁻¹) : horocycleRightDomain p h := by
  let w := horocycleRightTransverse p h⁻¹ z
  have hDom : horocycleRightDomain p (h⁻¹)⁻¹ = horocycleRightDomain p h :=
    congrArg (horocycleRightDomain p) (inv_inv h)
  exact ⟨w.val,hDom ▸ w.property⟩

private theorem continuous_horocycleRightTransverse (h : Ambient p) :
    Continuous (horocycleRightTransverse p h) :=
  (continuous_fst.comp (continuous_readHorocycleRight p h)).subtype_mk _

private theorem continuous_horocycleRightTransverseInv (h : Ambient p) :
    Continuous (horocycleRightTransverseInv p h) :=
  (continuous_fst.comp (continuous_readHorocycleRight p h⁻¹)).subtype_mk _

/-- Transverse reparametrization in a change of arithmetic representative
is a homeomorphism between the corresponding open coordinate domains. -/
noncomputable def horocycleRightTransverseHomeomorph (h : Ambient p) :
    horocycleRightDomain p h ≃ₜ horocycleRightDomain p h⁻¹ := by
  refine ⟨⟨horocycleRightTransverse p h,horocycleRightTransverseInv p h,?_,?_⟩,
    continuous_horocycleRightTransverse p h,continuous_horocycleRightTransverseInv p h⟩
  · intro z
    exact Subtype.ext (horocycleRightTransverse_inverse p h z)
  · intro z
    exact Subtype.ext (horocycleRightTransverse_inverse_of_eq p h⁻¹ h (inv_inv h) z)

theorem continuous_horocycleRightOffset (h : Ambient p) : Continuous (horocycleRightOffset p h) :=
  continuous_snd.comp (continuous_readHorocycleRight p h)

/-- At fixed transverse coordinates right multiplication changes the
longitudinal parameter by addition of the transverse offset. -/
theorem horocycleChartElement_rightTransition (h : Ambient p) (z : horocycleRightDomain p h) (t : ℝ) :
    horocycleChartElement p (z.val,t)*h = horocycleChartElement p
      ((horocycleRightTransverseHomeomorph p h z).val,t + horocycleRightOffset p h z) :=
  readHorocycleRight_eq p h z t

/-- The full chart change is transverse relabeling followed by translation
by the offset on each plaque. -/
noncomputable def horocycleRightCoordinateHomeomorph (h : Ambient p) :
    (horocycleRightDomain p h × ℝ) ≃ₜ (horocycleRightDomain p h⁻¹ × ℝ) := by
  let E := horocycleRightTransverseHomeomorph p h
  let b := horocycleRightOffset p h
  refine ⟨{ toFun := fun q => (E q.1,q.2+b q.1)
            invFun := fun q => (E.symm q.1,q.2-b (E.symm q.1))
            left_inv := ?_, right_inv := ?_ },?_,?_⟩
  · intro q
    simp only [E.symm_apply_apply,add_sub_cancel_right]
  · intro q
    simp only [E.apply_symm_apply,sub_add_cancel]
  · exact (E.continuous.comp continuous_fst).prodMk
      (continuous_snd.add ((continuous_horocycleRightOffset p h).comp continuous_fst))
  · exact (E.symm.continuous.comp continuous_fst).prodMk
      (continuous_snd.sub ((continuous_horocycleRightOffset p h).comp
        (E.symm.continuous.comp continuous_fst)))

/-- The chart isomorphism attached to a deck element identifies the two
coordinate representations of every point in its domain. -/
theorem arithmeticHorocycleChart_deck_change (g₁ g₂ : Ambient p) (δ : (diagonal p).range)
    (q : horocycleRightDomain p (g₁*δ.val*g₂⁻¹) × ℝ) :
    let q' := horocycleRightCoordinateHomeomorph p (g₁*δ.val*g₂⁻¹) q
    arithmeticHorocycleChart p g₁ (q.1.val,q.2) =
      arithmeticHorocycleChart p g₂ (q'.1.val,q'.2) := by
  let h := g₁*δ.val*g₂⁻¹
  let q' := horocycleRightCoordinateHomeomorph p h q
  have hq : horocycleChartElement p (q.1.val,q.2)*h =
      horocycleChartElement p (q'.1.val,q'.2) := horocycleChartElement_rightTransition p h q.1 q.2
  change QuotientGroup.mk (horocycleChartElement p (q.1.val,q.2)*g₁) =
    QuotientGroup.mk (horocycleChartElement p (q'.1.val,q'.2)*g₂)
  apply QuotientGroup.eq.mpr
  have he : (horocycleChartElement p (q.1.val,q.2)*g₁)*δ.val =
      horocycleChartElement p (q'.1.val,q'.2)*g₂ := by
    rw [← hq,show h = g₁*δ.val*g₂⁻¹ from rfl]
    simp only [← mul_assoc,inv_mul_cancel_right]
  rw [← he,inv_mul_cancel_left]
  exact δ.property

private theorem bottom_right_horocycleChartElement_mul (h : Ambient p)
    (z : ArithmeticHorocycleTransverse p) (t : ℝ) :
    (horocycleChartElement p (z,t)*h).1 1 1 = (horocycleChartElement p (z,0)*h).1 1 1 := by
  change (horocycleMatrix z.1 t*h.1) 1 1 = (horocycleMatrix z.1 0*h.1) 1 1
  rw [coe_mul,coe_mul]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  rfl

/-- The overlap of two quotient charts lifts to a right change of
representative determined by an element of the arithmetic subgroup. -/
theorem exists_rightTransition_of_eq_arithmeticHorocycleChart (g₁ g₂ : Ambient p)
    (q₁ q₂ : ArithmeticHorocycleTransverse p × ℝ)
    (hEq : arithmeticHorocycleChart p g₁ q₁ = arithmeticHorocycleChart p g₂ q₂) :
    ∃ (δ : (diagonal p).range)
      (z : horocycleRightDomain p (g₁ * δ.val * g₂⁻¹)),
      z.val = q₁.1 ∧
        ((horocycleRightTransverseHomeomorph p (g₁ * δ.val * g₂⁻¹) z).val,
          q₁.2 + horocycleRightOffset p (g₁ * δ.val * g₂⁻¹) z) = q₂ := by
  change QuotientGroup.mk (horocycleChartElement p q₁*g₁) =
    QuotientGroup.mk (horocycleChartElement p q₂*g₂) at hEq
  have hδ := QuotientGroup.eq.mp hEq
  let δ : (diagonal p).range :=
    ⟨(horocycleChartElement p q₁*g₁)⁻¹*(horocycleChartElement p q₂*g₂),hδ⟩
  let h := g₁ * δ.val * g₂⁻¹
  have hElements : horocycleChartElement p q₁*h = horocycleChartElement p q₂ := by
    change horocycleChartElement p q₁*(g₁*δ.val*g₂⁻¹) = _
    rw [← mul_assoc,← mul_assoc,show (horocycleChartElement p q₁*g₁)*δ.val =
      horocycleChartElement p q₂*g₂ from mul_inv_cancel_left _ _,mul_inv_cancel_right]
  have hz : q₁.1 ∈ horocycleRightDomain p h := by
    change (horocycleChartElement p (q₁.1,0)*h).1 1 1 ≠ 0
    rw [← bottom_right_horocycleChartElement_mul p h q₁.1 q₁.2]
    change (horocycleChartElement p q₁*h).1 1 1 ≠ 0
    rw [hElements,chartElement_bottom_right]
    exact q₂.1.1.2.property
  let z : horocycleRightDomain p h := ⟨q₁.1,hz⟩
  refine ⟨δ,z,rfl,(isOpenEmbedding_horocycleChartElement p).injective ?_⟩
  rw [← horocycleChartElement_rightTransition p h z]
  exact hElements

end Bugeaud

end

/- BugeaudVariableLeafCoordinates -/
section

/- Measurable transverse-dependent changes of the longitudinal
coordinate in horocycle chart overlaps. -/

namespace Bugeaud

open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z]

private noncomputable def mapLeafFibres (κ : Kernel Z ℝ) [IsMarkovKernel κ]
    (f : Z × ℝ → ℝ) (hf : Measurable f) : Kernel Z ℝ :=
  ⟨fun z => (κ z).map (fun s => f (z,s)),
    Measure.measurable_of_measurable_coe _ fun S hS => by
      have he (z : Z) : ((κ z).map (fun s => f (z,s))) S = κ z (Prod.mk z ⁻¹' (f ⁻¹' S)) :=
        Measure.map_apply (hf.comp measurable_prodMk_left) hS
      simp_rw [he]
      exact Kernel.measurable_kernel_prodMk_left (hf hS)⟩

private instance (κ : Kernel Z ℝ) [IsMarkovKernel κ] (f : Z × ℝ → ℝ) (hf : Measurable f) :
    IsMarkovKernel (mapLeafFibres κ f hf) :=
  ⟨fun _ => Measure.isProbabilityMeasure_map (hf.comp measurable_prodMk_left).aemeasurable⟩

/-- The conditional longitudinal law transforms fibre by fibre under a
measurable change that fixes the transverse coordinate. -/
theorem horizontalLeafKernel_map_fibres (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν]
    (f : Z × ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂ν.map Prod.fst,
      horizontalLeafKernel (ν.map (fun q => (q.1,f q))) z =
        (horizontalLeafKernel ν z).map (fun s => f (z,s)) := by
  let F (q : Z × ℝ) := (q.1,f q)
  have hF : Measurable F := measurable_fst.prodMk hf
  let ρ := ν.map Prod.fst
  let ν' := ν.map F
  let κ := horizontalLeafKernel ν
  let η := mapLeafFibres κ f hf
  have hMarg : ν'.map Prod.fst = ρ := by
    change (ν.map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    rfl
  have hComp : ρ ⊗ₘ η = ν' := by
    change ρ ⊗ₘ η = ν.map F
    rw [← horizontalLeafKernel_disintegrates ν]
    ext A hA
    rw [Measure.compProd_apply hA,Measure.map_apply hF hA,Measure.compProd_apply (hF hA)]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z => by
      change ((κ z).map (fun s => f (z,s))) (Prod.mk z ⁻¹' A) = κ z (Prod.mk z ⁻¹' (F ⁻¹' A))
      exact Measure.map_apply (show Measurable (fun s : ℝ => f (z,s)) from hf.comp measurable_prodMk_left)
        (measurable_prodMk_left hA)
  have hEq : ρ ⊗ₘ horizontalLeafKernel ν' = ρ ⊗ₘ η := by
    rw [hComp,← hMarg]
    exact horizontalLeafKernel_disintegrates ν'
  exact Kernel.ae_eq_of_compProd_eq hEq

/-- A fibre-dependent affine coordinate change still acts by one fixed
dilation after centering at the distinguished point. -/
theorem centeredHorizontalLeafMeasure_map_affine_fibres (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν]
    (a : ℝ) (b : Z → ℝ) (hb : Measurable b) :
    ∀ᵐ z ∂ν.map Prod.fst, ∀ t : ℝ,
      centeredHorizontalLeafMeasure (ν.map (fun q => (q.1,a*q.2+b q.1))) z (a*t+b z) =
        (centeredHorizontalLeafMeasure ν z t).map (fun s => a*s) := by
  let f (q : Z × ℝ) := a*q.2+b q.1
  have hf : Measurable f := (measurable_snd.const_mul a).add (hb.comp measurable_fst)
  filter_upwards [horizontalLeafKernel_map_fibres ν f hf] with z hz t
  have hAff : Measurable (fun s : ℝ => f (z,s)) := hf.comp measurable_prodMk_left
  have hC : Measurable (fun s : ℝ => s-(a*t+b z)) := measurable_id.sub_const _
  have ht : Measurable (fun s : ℝ => s-t) := measurable_id.sub_const t
  have ha : Measurable (fun s : ℝ => a*s) := measurable_id.const_mul a
  unfold centeredHorizontalLeafMeasure
  rw [hz,Measure.map_map hC hAff,Measure.map_map ha ht]
  congr 1
  funext s
  simp only [f,comp_apply]
  ring

/-- Centering is compatible with a transverse measurable embedding. -/
theorem centeredHorizontalLeafMeasure_relabel_embedding {W : Type*} [MeasurableSpace W]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (e : Z → W) (he : MeasurableEmbedding e) :
    ∀ᵐ z ∂ν.map Prod.fst, ∀ t : ℝ,
      centeredHorizontalLeafMeasure (ν.map (Prod.map e id)) (e z) t =
        centeredHorizontalLeafMeasure ν z t := by
  filter_upwards [horizontalLeafKernel_relabel_embedding ν e he] with z hz t
  unfold centeredHorizontalLeafMeasure
  rw [hz]

/-- In a chart overlap, relabeling the transverse coordinate and shifting
along each plaque leaves the centered law unchanged. -/
theorem centeredHorizontalLeafMeasure_relabel_shift {W : Type*} [MeasurableSpace W]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (e : Z ≃ᵐ W) (b : Z → ℝ) (hb : Measurable b) :
    ∀ᵐ z ∂ν.map Prod.fst, ∀ t : ℝ,
      centeredHorizontalLeafMeasure (ν.map (fun q => (e q.1,q.2+b q.1))) (e z) (t+b z) =
        centeredHorizontalLeafMeasure ν z t := by
  let F (q : Z × ℝ) := (q.1,q.2+b q.1)
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
  let ν' := ν.map F
  have hMarg : ν'.map Prod.fst = ν.map Prod.fst := by
    change (ν.map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    rfl
  have hMap : ν'.map (Prod.map e id) = ν.map (fun q => (e q.1,q.2+b q.1)) := by
    change (ν.map F).map (Prod.map e id) = _
    rw [Measure.map_map (e.measurable.prodMap measurable_id) hF]
    rfl
  have he := centeredHorizontalLeafMeasure_relabel_embedding ν' e e.measurableEmbedding
  rw [hMarg] at he
  have hE := centeredHorizontalLeafMeasure_map_affine_fibres ν 1 b hb
  simp only [one_mul] at hE
  filter_upwards [he,hE] with z hz hz' t
  have hLast := hz' t
  change centeredHorizontalLeafMeasure ν' z (t+b z) =
    (centeredHorizontalLeafMeasure ν z t).map id at hLast
  rw [Measure.map_id] at hLast
  exact (centeredHorizontalLeafMeasure_congr_measure hMap.symm (e z) (t+b z)).trans
    ((hz (t+b z)).trans hLast)

end Bugeaud

end

/- BugeaudLocalLeafOverlap -/
section

/- Projective compatibility of local horocycle measures on measurable
parts of a flow box. -/

namespace Bugeaud

open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z]

private noncomputable def restrictLeafFibres (κ : Kernel Z ℝ) [IsFiniteKernel κ]
    {A : Set (Z × ℝ)} (hA : MeasurableSet A) : Kernel Z ℝ :=
  ⟨fun z => (κ z).restrict (Prod.mk z ⁻¹' A),
    Measure.measurable_of_measurable_coe _ fun S hS => by
      simp_rw [Measure.restrict_apply hS]
      exact Kernel.measurable_kernel_prodMk_left (κ := κ) ((measurable_snd hS).inter hA)⟩

private instance (κ : Kernel Z ℝ) [IsFiniteKernel κ] {A : Set (Z × ℝ)} (hA : MeasurableSet A) :
    IsFiniteKernel (restrictLeafFibres κ hA) :=
  ⟨⟨κ.bound,κ.bound_lt_top,fun z =>
    ((Measure.restrict_le_self (μ := κ z)) univ).trans (Kernel.measure_le_bound _ _ _)⟩⟩

private theorem restrict_compProd_fibres (ρ : Measure Z) [IsFiniteMeasure ρ]
    (κ : Kernel Z ℝ) [IsFiniteKernel κ] {A : Set (Z × ℝ)} (hA : MeasurableSet A) :
    (ρ ⊗ₘ κ).restrict A = ρ ⊗ₘ restrictLeafFibres κ hA := by
  ext B hB
  rw [Measure.restrict_apply hB,Measure.compProd_apply (hB.inter hA),Measure.compProd_apply hB]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun z => by
    change κ z (Prod.mk z ⁻¹' (B ∩ A)) = ((κ z).restrict (Prod.mk z ⁻¹' A)) (Prod.mk z ⁻¹' B)
    rw [Measure.restrict_apply (measurable_prodMk_left hB),preimage_inter]

/-- Restricting a flow-box measure to a measurable portion restricts each
plaque measure to that portion up to its normalization factor. -/
theorem horizontalLeafKernel_restrict_fibres (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν]
    {A : Set (Z × ℝ)} (hA : MeasurableSet A) :
    ∀ᵐ z ∂ν.map Prod.fst,
      horizontalLeafKernel ν z (Prod.mk z ⁻¹' A) • horizontalLeafKernel (ν.restrict A) z =
        (horizontalLeafKernel ν z).restrict (Prod.mk z ⁻¹' A) := by
  let ν' := ν.restrict A
  let ρ := ν.map Prod.fst
  let κ := horizontalLeafKernel ν
  let κ' := horizontalLeafKernel ν'
  let w (z : Z) := κ z (Prod.mk z ⁻¹' A)
  have hw : Measurable w := Kernel.measurable_kernel_prodMk_left hA
  have hν' : ν' = ρ ⊗ₘ restrictLeafFibres κ hA := by
    change ν.restrict A = _
    nth_rw 1 [← horizontalLeafKernel_disintegrates ν]
    exact restrict_compProd_fibres ρ κ hA
  have hρ' : ν'.map Prod.fst = ρ.withDensity w := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB,withDensity_apply _ hB,hν']
    have he : (Prod.fst : Z × ℝ → Z) ⁻¹' B = B ×ˢ univ := by ext q; simp
    rw [he,Measure.compProd_apply_prod hB MeasurableSet.univ]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z => by
      change ((κ z).restrict (Prod.mk z ⁻¹' A)) univ = κ z (Prod.mk z ⁻¹' A)
      rw [Measure.restrict_apply_univ]
  let η := κ'.withDensity (fun z (_ : ℝ) => w z)
  have hwm : Measurable (Function.uncurry (fun z (_ : ℝ) => w z)) := hw.comp measurable_fst
  have hη (z : Z) : η z = w z • κ' z := by
    change (κ'.withDensity (fun z (_ : ℝ) => w z)) z = _
    rw [Kernel.withDensity_apply _ hwm,withDensity_const]
  let : IsFiniteKernel η := Kernel.isFiniteKernel_withDensity_of_bounded κ' ENNReal.one_ne_top
    (fun z _ => prob_le_one (μ := κ z))
  have hC : (ρ.withDensity w) ⊗ₘ κ' = ρ ⊗ₘ η := by
    ext B hB
    rw [Measure.compProd_apply hB,Measure.compProd_apply hB,
      lintegral_withDensity_eq_lintegral_mul ρ hw (Kernel.measurable_kernel_prodMk_left hB)]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z => by
      change w z * κ' z (Prod.mk z ⁻¹' B) = η z (Prod.mk z ⁻¹' B)
      rw [hη,Measure.smul_apply,smul_eq_mul]
  have hκ : ρ ⊗ₘ η = ρ ⊗ₘ restrictLeafFibres κ hA := calc
    ρ ⊗ₘ η = (ρ.withDensity w) ⊗ₘ κ' := hC.symm
    _ = ν'.map Prod.fst ⊗ₘ κ' := by rw [hρ']
    _ = ν' := horizontalLeafKernel_disintegrates ν'
    _ = ρ ⊗ₘ restrictLeafFibres κ hA := hν'
  filter_upwards [Kernel.ae_eq_of_compProd_eq hκ] with z hz
  change w z • κ' z = restrictLeafFibres κ hA z
  rw [← hη,hz]


/-- Centering carries a restriction on a plaque to the corresponding
restriction in relative horocycle coordinates. -/
theorem centeredHorizontalLeafMeasure_restrict_fibres (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν]
    {A : Set (Z × ℝ)} (hA : MeasurableSet A) :
    ∀ᵐ z ∂ν.map Prod.fst, ∀ t : ℝ,
      horizontalLeafKernel ν z (Prod.mk z ⁻¹' A) • centeredHorizontalLeafMeasure (ν.restrict A) z t =
        (centeredHorizontalLeafMeasure ν z t).restrict
          ((fun r : ℝ => r+t) ⁻¹' (Prod.mk z ⁻¹' A)) := by
  filter_upwards [horizontalLeafKernel_restrict_fibres ν hA] with z hz t
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subRight t).toMeasurableEquiv
  let T := Prod.mk z ⁻¹' A
  let c := horizontalLeafKernel ν z T
  have he : e ⁻¹' ((fun r : ℝ => r+t) ⁻¹' T) = T := by
    ext s
    change s-t+t ∈ T ↔ s ∈ T
    rw [sub_add_cancel]
  change c • ((horizontalLeafKernel (ν.restrict A) z).map e) =
    ((horizontalLeafKernel ν z).map e).restrict ((fun r : ℝ => r+t) ⁻¹' T)
  rw [← Measure.map_smul, e.restrict_map, he]
  exact congrArg (Measure.map e) hz

end Bugeaud

end

/- BugeaudLeafGoodPoints -/
section

/- Almost every point of a flow box is in the support of its plaque
conditional probability. This supplies positive normalizing masses. -/

namespace Bugeaud

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z]

private theorem horizontalLeafKernel_ae_pos_of_mem_open (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν]
    {I : Set ℝ} (hI : IsOpen I) :
    ∀ᵐ q ∂ν, q.2 ∈ I → 0 < horizontalLeafKernel ν q.1 I := by
  let κ := horizontalLeafKernel ν
  have h : ∀ᵐ q ∂((ν.map Prod.fst) ⊗ₘ horizontalLeafKernel ν),
      q.2 ∈ I → 0 < horizontalLeafKernel ν q.1 I := by
    apply Measure.ae_compProd_of_ae_ae
    · have hM : Measurable (fun q : Z × ℝ => κ q.1 I) :=
        (κ.measurable_coe hI.measurableSet).comp measurable_fst
      have he : {q : Z × ℝ | (q.2 ∈ I → 0 < κ q.1 I)} =
          (Prod.snd ⁻¹' I)ᶜ ∪ {q : Z × ℝ | 0 < κ q.1 I} := by
        ext q
        simp [imp_iff_not_or]
      rw [he]
      exact (measurable_snd hI.measurableSet).compl.union (measurableSet_lt measurable_const hM)
    · apply Eventually.of_forall
      intro z
      filter_upwards [support_mem_ae (μ := κ z)] with t ht htI
      exact (mem_support_iff_forall t).mp ht I (hI.mem_nhds htI)

  simpa only [horizontalLeafKernel_disintegrates ν] using h

/-- Almost every longitudinal coordinate is in the topological support of
its conditional law. -/
theorem horizontalLeafKernel_ae_mem_support (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] :
    ∀ᵐ q ∂ν, q.2 ∈ (horizontalLeafKernel ν q.1).support := by
  have hAll := ae_all_iff.2 (fun (l : ℚ) => ae_all_iff.2 (fun (r : ℚ) =>
    horizontalLeafKernel_ae_pos_of_mem_open ν (I := Ioo (l : ℝ) (r : ℝ)) isOpen_Ioo))
  filter_upwards [hAll] with q hq
  apply (mem_support_iff_forall q.2).mpr
  intro U hU
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨l,hl₁,hl₂⟩ := exists_rat_btwn (show q.2-ε < q.2 by linarith)
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (show q.2 < q.2+ε by linarith)
  have hInterval : Ioo (l : ℝ) (r : ℝ) ⊆ Metric.ball q.2 ε := by
    intro t ht
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (hq l r ⟨hl₂,hr₁⟩).trans_le (measure_mono (hInterval.trans hSub))

/-- The centered conditional law gives positive mass to every
neighborhood of the origin at almost every flow-box point. -/
theorem centeredHorizontalLeafMeasure_ae_zero_mem_support (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] :
    ∀ᵐ q ∂ν, 0 ∈ (centeredHorizontalLeafMeasure ν q.1 q.2).support := by
  filter_upwards [horizontalLeafKernel_ae_mem_support ν] with q hq
  apply (mem_support_iff_forall (0 : ℝ)).mpr
  intro U hU
  obtain ⟨V,hVU,hV,hV0⟩ := mem_nhds_iff.mp hU
  let f (s : ℝ) := s-q.2
  have hf : Continuous f := continuous_id.sub continuous_const
  have hV' : f ⁻¹' V ∈ 𝓝 q.2 :=
    (hV.preimage hf).mem_nhds (show f q.2 ∈ V by simpa [f] using hV0)
  have hPos := (mem_support_iff_forall q.2).mp hq (f ⁻¹' V) hV'
  have hMap : centeredHorizontalLeafMeasure ν q.1 q.2 V = horizontalLeafKernel ν q.1 (f ⁻¹' V) :=
    Measure.map_apply hf.measurable hV.measurableSet
  rw [← hMap] at hPos
  exact hPos.trans_le (measure_mono hVU)

/-- The projective normalization on an open overlap never vanishes at
almost every point of the overlap, for the measure restricted there. -/
theorem horizontalLeafKernel_ae_pos_overlap [TopologicalSpace Z] [BorelSpace Z]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] {A : Set (Z × ℝ)} (hA : IsOpen A) :
    ∀ᵐ q ∂ν.restrict A, 0 < horizontalLeafKernel ν q.1 (Prod.mk q.1 ⁻¹' A) := by
  filter_upwards [ae_restrict_of_ae (horizontalLeafKernel_ae_mem_support ν),ae_restrict_mem hA.measurableSet]
    with q hs hq
  have hOpen : IsOpen (Prod.mk q.1 ⁻¹' A) := hA.preimage (continuous_const.prodMk continuous_id)
  exact (mem_support_iff_forall q.2).mp hs _ (hOpen.mem_nhds hq)

end Bugeaud

end

/- BugeaudArithmeticOverlap -/
section

/- Measurable portions of two arithmetic horocycle flow boxes that are
identified by a fixed arithmetic deck element. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]

/-- An embedded product chart for the upper-horocycle foliation. -/
structure ArithmeticHorocycleFlowbox where
  center : Ambient p
  transverse : Set (ArithmeticHorocycleTransverse p)
  longitudinal : Set ℝ
  transverse_open : IsOpen transverse
  longitudinal_open : IsOpen longitudinal
  isOpenEmbedding : IsOpenEmbedding (fun q : transverse ×ˢ longitudinal =>
    arithmeticHorocycleChart p center q.val)

abbrev ArithmeticHorocycleFlowbox.domain (B : ArithmeticHorocycleFlowbox p) :
    Set (ArithmeticHorocycleTransverse p × ℝ) := B.transverse ×ˢ B.longitudinal

noncomputable abbrev ArithmeticHorocycleFlowbox.chart (B : ArithmeticHorocycleFlowbox p) :
    B.domain p → SliceQuotient p := fun q => arithmeticHorocycleChart p B.center q.val

theorem ArithmeticHorocycleFlowbox.domain_open (B : ArithmeticHorocycleFlowbox p) : IsOpen (B.domain p) :=
  B.transverse_open.prod B.longitudinal_open

variable (B C : ArithmeticHorocycleFlowbox p) (δ : (diagonal p).range)

private noncomputable abbrev deckMatrix : Ambient p := B.center * δ.val * C.center⁻¹

private abbrev leftCoords := horocycleRightDomain p (deckMatrix p B C δ) × ℝ
private abbrev rightCoords := horocycleRightDomain p (deckMatrix p B C δ)⁻¹ × ℝ

private noncomputable abbrev deckCoordChange : leftCoords p B C δ ≃ₜ rightCoords p B C δ :=
  horocycleRightCoordinateHomeomorph p (deckMatrix p B C δ)

private def leftCoordsInclusion : leftCoords p B C δ → ArithmeticHorocycleTransverse p × ℝ :=
  Prod.map Subtype.val id

private def rightCoordsInclusion : rightCoords p B C δ → ArithmeticHorocycleTransverse p × ℝ :=
  Prod.map Subtype.val id

private theorem leftCoordsInclusion_open : IsOpenEmbedding (leftCoordsInclusion p B C δ) :=
  (isOpen_horocycleRightDomain p (deckMatrix p B C δ)).isOpenEmbedding_subtypeVal.prodMap
    ((Homeomorph.refl ℝ).isOpenEmbedding)

private theorem rightCoordsInclusion_open : IsOpenEmbedding (rightCoordsInclusion p B C δ) :=
  (isOpen_horocycleRightDomain p (deckMatrix p B C δ)⁻¹).isOpenEmbedding_subtypeVal.prodMap
    ((Homeomorph.refl ℝ).isOpenEmbedding)

/-- Portion of the source coordinates contained in both charts with the
specified deck identification. -/
private noncomputable def leftDeckOverlap : Set (leftCoords p B C δ) :=
  (leftCoordsInclusion p B C δ) ⁻¹' B.domain p ∩
    ((rightCoordsInclusion p B C δ) ∘ (deckCoordChange p B C δ)) ⁻¹' C.domain p

private noncomputable def rightDeckOverlap : Set (rightCoords p B C δ) :=
  (deckCoordChange p B C δ) '' leftDeckOverlap p B C δ

private theorem leftDeckOverlap_open : IsOpen (leftDeckOverlap p B C δ) :=
  ((B.domain_open p).preimage (leftCoordsInclusion_open p B C δ).continuous).inter
    ((C.domain_open p).preimage ((rightCoordsInclusion_open p B C δ).continuous.comp
      (deckCoordChange p B C δ).continuous))

private theorem rightDeckOverlap_open : IsOpen (rightDeckOverlap p B C δ) :=
  (deckCoordChange p B C δ).isOpenMap _ (leftDeckOverlap_open p B C δ)

private theorem leftDeckOverlap_map : MapsTo (leftCoordsInclusion p B C δ)
    (leftDeckOverlap p B C δ) (B.domain p) := fun _ h => h.1

private theorem rightDeckOverlap_map : MapsTo (rightCoordsInclusion p B C δ)
    (rightDeckOverlap p B C δ) (C.domain p) := by
  rintro _ ⟨q,hq,rfl⟩
  exact hq.2

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

private noncomputable def leftDeckMeasure (ν : Measure (SliceQuotient p)) : Measure (leftCoords p B C δ) :=
  embeddedCoordinateMeasure ν (leftDeckOverlap p B C δ)
    (fun q => arithmeticHorocycleChart p B.center (leftCoordsInclusion p B C δ q.val))

private noncomputable def rightDeckMeasure (ν : Measure (SliceQuotient p)) : Measure (rightCoords p B C δ) :=
  embeddedCoordinateMeasure ν (rightDeckOverlap p B C δ)
    (fun q => arithmeticHorocycleChart p C.center (rightCoordsInclusion p B C δ q.val))

private instance (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] :
    IsFiniteMeasure (leftDeckMeasure p B C δ ν) := by
  unfold leftDeckMeasure
  infer_instance

private instance (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] :
    IsFiniteMeasure (rightDeckMeasure p B C δ ν) := by
  unfold rightDeckMeasure
  infer_instance

private theorem leftDeckEmbedding : MeasurableEmbedding (fun q : leftDeckOverlap p B C δ =>
    arithmeticHorocycleChart p B.center (leftCoordsInclusion p B C δ q.val)) :=
  (B.isOpenEmbedding.comp <| (leftCoordsInclusion_open p B C δ).restrict
    (leftDeckOverlap_map p B C δ) (leftDeckOverlap_open p B C δ)).measurableEmbedding

private theorem rightDeckEmbedding : MeasurableEmbedding (fun q : rightDeckOverlap p B C δ =>
    arithmeticHorocycleChart p C.center (rightCoordsInclusion p B C δ q.val)) :=
  (C.isOpenEmbedding.comp <| (rightCoordsInclusion_open p B C δ).restrict
    (rightDeckOverlap_map p B C δ) (rightDeckOverlap_open p B C δ)).measurableEmbedding

/-- Both charts represent the same finite overlap measure under the deck
coordinate isomorphism. -/
private theorem deckMeasure_map (ν : Measure (SliceQuotient p)) :
    (leftDeckMeasure p B C δ ν).map (deckCoordChange p B C δ) = rightDeckMeasure p B C δ ν := by
  apply embeddedCoordinateMeasure_reparametrize ν (leftDeckEmbedding p B C δ) (rightDeckEmbedding p B C δ)
    (deckCoordChange p B C δ).toMeasurableEquiv
  · exact (deckCoordChange p B C δ).injective.preimage_image _
  · intro x y he
    change (deckCoordChange p B C δ) x.val = y.val at he
    rw [← he]
    exact arithmeticHorocycleChart_deck_change p B.center C.center δ x.val

private theorem chartMeasure_restrict_to_subchart {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (ν : Measure (SliceQuotient p)) (B : ArithmeticHorocycleFlowbox p)
    (j : Q → ArithmeticHorocycleTransverse p × ℝ) (hj : IsOpenEmbedding j)
    {A : Set Q} (hA : IsOpen A) (hMaps : MapsTo j A (B.domain p)) :
    let μ := embeddedCoordinateMeasure ν A (fun q => arithmeticHorocycleChart p B.center (j q.val))
    μ.map j = (arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal).restrict (j '' A) := by
  let S := j '' A
  let D := B.domain p
  have hS : IsOpen S := hj.isOpenMap _ hA
  have hS_D : S ⊆ D := image_subset_iff.mpr hMaps
  have hSub : IsOpen (j ⁻¹' (S ∩ D)) := (hS.inter (B.domain_open p)).preimage hj.continuous
  have hΦ : MeasurableEmbedding (fun q : (j ⁻¹' (S ∩ D) : Set Q) =>
      B.chart p ⟨j q.val,q.property.2⟩) := by
    have H : MapsTo j (j ⁻¹' (S ∩ D)) D := fun _ h => h.2
    exact (B.isOpenEmbedding.comp (hj.restrict H hSub)).measurableEmbedding
  have hRed := embeddedCoordinateMeasure_restrict_into ν B.isOpenEmbedding.measurableEmbedding
    hS.measurableSet j hj.measurableEmbedding (image_subset_range _ _) hΦ
  have hDom : j ⁻¹' (S ∩ D) = A := by
    change j ⁻¹' (j '' A ∩ D) = A
    rw [inter_eq_left.mpr hS_D,hj.injective.preimage_image]
  let F (A' : Set Q) := embeddedCoordinateMeasure ν A'
    (fun q => arithmeticHorocycleChart p B.center (j q.val))
  change (arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal).restrict S =
    (F (j ⁻¹' (S ∩ D))).map j at hRed
  rw [hDom] at hRed
  exact hRed.symm

private theorem leftDeckMeasure_maps_to_restriction (ν : Measure (SliceQuotient p)) :
    (leftDeckMeasure p B C δ ν).map (leftCoordsInclusion p B C δ) =
      (arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal).restrict
        ((leftCoordsInclusion p B C δ) '' leftDeckOverlap p B C δ) :=
  chartMeasure_restrict_to_subchart p ν B _ (leftCoordsInclusion_open p B C δ)
    (leftDeckOverlap_open p B C δ) (leftDeckOverlap_map p B C δ)

private theorem rightDeckMeasure_maps_to_restriction (ν : Measure (SliceQuotient p)) :
    (rightDeckMeasure p B C δ ν).map (rightCoordsInclusion p B C δ) =
      (arithmeticFlowboxMeasure p ν C.center C.transverse C.longitudinal).restrict
        ((rightCoordsInclusion p B C δ) '' rightDeckOverlap p B C δ) :=
  chartMeasure_restrict_to_subchart p ν C _ (rightCoordsInclusion_open p B C δ)
    (rightDeckOverlap_open p B C δ) (rightDeckOverlap_map p B C δ)

/-- Centered conditional laws of the common restricted measure agree in
both charts on each fixed deck overlap. -/
theorem deckCenteredLeafMeasure_eq (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] :
    ∀ᵐ q ∂(leftDeckMeasure p B C δ ν),
      let q' := deckCoordChange p B C δ q
      centeredHorizontalLeafMeasure (rightDeckMeasure p B C δ ν) q'.1 q'.2 =
        centeredHorizontalLeafMeasure (leftDeckMeasure p B C δ ν) q.1 q.2 := by
  let h := deckMatrix p B C δ
  let e := (horocycleRightTransverseHomeomorph p h).toMeasurableEquiv
  let b := horocycleRightOffset p h
  have hB : Measurable b := (continuous_horocycleRightOffset p h).measurable
  have hEq := centeredHorizontalLeafMeasure_relabel_shift (leftDeckMeasure p B C δ ν) e b hB
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hEq] with q hq
  have hMap := deckMeasure_map p B C δ ν
  exact (centeredHorizontalLeafMeasure_congr_measure hMap.symm _ _).trans (hq q.2)

/-- Centered conditional laws from the two original boxes, after
restricting to their common deck overlap, agree almost everywhere. -/
theorem deckFlowboxLeaf_restricted_eq (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] :
    ∀ᵐ q ∂(leftDeckMeasure p B C δ ν),
      let q' := deckCoordChange p B C δ q
      let μ := arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal
      let μ' := arithmeticFlowboxMeasure p ν C.center C.transverse C.longitudinal
      let S := (leftCoordsInclusion p B C δ) '' leftDeckOverlap p B C δ
      let S' := (rightCoordsInclusion p B C δ) '' rightDeckOverlap p B C δ
      centeredHorizontalLeafMeasure (μ'.restrict S') q'.1.val q'.2 =
        centeredHorizontalLeafMeasure (μ.restrict S) q.1.val q.2 := by
  let h := deckMatrix p B C δ
  let κ := leftDeckMeasure p B C δ ν
  let κ' := rightDeckMeasure p B C δ ν
  let e := deckCoordChange p B C δ
  let j : horocycleRightDomain p h → ArithmeticHorocycleTransverse p := Subtype.val
  let j' : horocycleRightDomain p h⁻¹ → ArithmeticHorocycleTransverse p := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe (isOpen_horocycleRightDomain p h).measurableSet
  have hj' : MeasurableEmbedding j' := MeasurableEmbedding.subtype_coe (isOpen_horocycleRightDomain p h⁻¹).measurableSet
  have hL := ae_of_ae_map measurable_fst.aemeasurable (centeredHorizontalLeafMeasure_relabel_embedding κ j hj)
  have hR := ae_of_ae_map measurable_fst.aemeasurable (centeredHorizontalLeafMeasure_relabel_embedding κ' j' hj')
  have hMap := deckMeasure_map p B C δ ν
  have hRa : ∀ᵐ q ∂κ.map e, ∀ t : ℝ,
      centeredHorizontalLeafMeasure (κ'.map (Prod.map j' id)) (j' q.1) t =
        centeredHorizontalLeafMeasure κ' q.1 t := by
    rw [hMap]
    exact hR
  filter_upwards [deckCenteredLeafMeasure_eq p B C δ ν,hL,ae_of_ae_map e.continuous.measurable.aemeasurable hRa]
    with q hBase hLeft hRight
  have hMapL := leftDeckMeasure_maps_to_restriction p B C δ ν
  have hMapR := rightDeckMeasure_maps_to_restriction p B C δ ν
  exact (centeredHorizontalLeafMeasure_congr_measure hMapR.symm _ _).trans
    ((hRight (e q).2).trans (hBase.trans ((hLeft q.2).symm.trans
      (centeredHorizontalLeafMeasure_congr_measure hMapL _ _))))

private noncomputable abbrev leftOverlapAmbient : Set (ArithmeticHorocycleTransverse p × ℝ) :=
  (leftCoordsInclusion p B C δ) '' leftDeckOverlap p B C δ

private noncomputable abbrev rightOverlapAmbient : Set (ArithmeticHorocycleTransverse p × ℝ) :=
  (rightCoordsInclusion p B C δ) '' rightDeckOverlap p B C δ

omit [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
  [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
private theorem leftOverlapAmbient_open : IsOpen (leftOverlapAmbient p B C δ) :=
  (leftCoordsInclusion_open p B C δ).isOpenMap _ (leftDeckOverlap_open p B C δ)

omit [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
  [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
private theorem rightOverlapAmbient_open : IsOpen (rightOverlapAmbient p B C δ) :=
  (rightCoordsInclusion_open p B C δ).isOpenMap _ (rightDeckOverlap_open p B C δ)

private noncomputable def commonRelativePlaque (q : leftCoords p B C δ) : Set ℝ :=
  (fun r : ℝ => r+q.2) ⁻¹' (Prod.mk q.1.val ⁻¹' leftOverlapAmbient p B C δ)

omit [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
  [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
private theorem commonRelativePlaque_eq (q : leftCoords p B C δ) :
    let q' := deckCoordChange p B C δ q
    commonRelativePlaque p B C δ q =
      (fun r : ℝ => r+q'.2) ⁻¹' (Prod.mk q'.1.val ⁻¹' rightOverlapAmbient p B C δ) := by
  let e := deckCoordChange p B C δ
  let j := leftCoordsInclusion p B C δ
  let j' := rightCoordsInclusion p B C δ
  ext r
  let qL : leftCoords p B C δ := (q.1,r+q.2)
  let qR : rightCoords p B C δ := ((e q).1,r+(e q).2)
  have he : e qL = qR := by
    apply Prod.ext
    · rfl
    · exact add_assoc r q.2 (horocycleRightOffset p (deckMatrix p B C δ) q.1)
  change j qL ∈ j '' leftDeckOverlap p B C δ ↔ j' qR ∈ j' '' (e '' leftDeckOverlap p B C δ)
  constructor
  · rintro ⟨w,hw,hEq⟩
    have heq : w = qL := (leftCoordsInclusion_open p B C δ).injective hEq
    exact ⟨e w,⟨w,hw,rfl⟩,congrArg j' ((congrArg e heq).trans he)⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,hEq⟩
    have heq : e w = qR := (rightCoordsInclusion_open p B C δ).injective hEq
    exact ⟨w,hw,congrArg j (e.injective (heq.trans he.symm))⟩

/-- The two original local plaque measures are projectively equal on the
common recentered interval, with finite positive proportionality factors. -/
theorem deckFlowboxLeaf_projective (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] :
    ∀ᵐ q ∂(leftDeckMeasure p B C δ ν),
      let q' := deckCoordChange p B C δ q
      let μ := arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal
      let μ' := arithmeticFlowboxMeasure p ν C.center C.transverse C.longitudinal
      let V := commonRelativePlaque p B C δ q
      ∃ (c c' : ℝ≥0∞), 0 < c ∧ c ≠ ∞ ∧ 0 < c' ∧ c' ≠ ∞ ∧
        c' • (centeredHorizontalLeafMeasure μ q.1.val q.2).restrict V =
          c • (centeredHorizontalLeafMeasure μ' q'.1.val q'.2).restrict V := by
  let κ := leftDeckMeasure p B C δ ν
  let κ' := rightDeckMeasure p B C δ ν
  let μ := arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal
  let μ' := arithmeticFlowboxMeasure p ν C.center C.transverse C.longitudinal
  let S := leftOverlapAmbient p B C δ
  let S' := rightOverlapAmbient p B C δ
  let e := deckCoordChange p B C δ
  let j := leftCoordsInclusion p B C δ
  let j' := rightCoordsInclusion p B C δ
  have hL₁ := ae_restrict_of_ae (s := S) (ae_of_ae_map measurable_fst.aemeasurable
    (centeredHorizontalLeafMeasure_restrict_fibres μ (leftOverlapAmbient_open p B C δ).measurableSet))
  have hR₁ := ae_restrict_of_ae (s := S') (ae_of_ae_map measurable_fst.aemeasurable
    (centeredHorizontalLeafMeasure_restrict_fibres μ' (rightOverlapAmbient_open p B C δ).measurableSet))
  have hL₂ := horizontalLeafKernel_ae_pos_overlap μ (leftOverlapAmbient_open p B C δ)
  have hR₂ := horizontalLeafKernel_ae_pos_overlap μ' (rightOverlapAmbient_open p B C δ)
  have hMapL := leftDeckMeasure_maps_to_restriction p B C δ ν
  have hMapR := rightDeckMeasure_maps_to_restriction p B C δ ν
  have hMap := deckMeasure_map p B C δ ν
  have hLfilter : ae (κ.map j) ≤ ae (μ.restrict S) := by rw [hMapL]
  have hRfilter : ae (κ.map (j' ∘ e)) ≤ ae (μ'.restrict S') := by
    rw [← Measure.map_map (rightCoordsInclusion_open p B C δ).continuous.measurable e.continuous.measurable,
      hMap,hMapR]
  filter_upwards [deckFlowboxLeaf_restricted_eq p B C δ ν,
    ae_of_ae_map (leftCoordsInclusion_open p B C δ).continuous.measurable.aemeasurable (hL₁.filter_mono hLfilter),
    ae_of_ae_map (leftCoordsInclusion_open p B C δ).continuous.measurable.aemeasurable (hL₂.filter_mono hLfilter),
    ae_of_ae_map (((rightCoordsInclusion_open p B C δ).continuous.comp e.continuous).measurable.aemeasurable)
      (hR₁.filter_mono hRfilter),
    ae_of_ae_map (((rightCoordsInclusion_open p B C δ).continuous.comp e.continuous).measurable.aemeasurable)
      (hR₂.filter_mono hRfilter)]
    with q hBase hLeft hPos hRight hPos'
  let q' := e q
  let c := horizontalLeafKernel μ q.1.val (Prod.mk q.1.val ⁻¹' S)
  let c' := horizontalLeafKernel μ' q'.1.val (Prod.mk q'.1.val ⁻¹' S')
  refine ⟨c,c',hPos,measure_ne_top _ _,hPos',measure_ne_top _ _,?_⟩
  have hL := hLeft q.2
  have hR := hRight q'.2
  change c • centeredHorizontalLeafMeasure (μ.restrict S) q.1.val q.2 =
    (centeredHorizontalLeafMeasure μ q.1.val q.2).restrict (commonRelativePlaque p B C δ q) at hL
  change c' • centeredHorizontalLeafMeasure (μ'.restrict S') q'.1.val q'.2 =
    (centeredHorizontalLeafMeasure μ' q'.1.val q'.2).restrict
      ((fun r : ℝ => r+q'.2) ⁻¹' (Prod.mk q'.1.val ⁻¹' S')) at hR
  rw [← commonRelativePlaque_eq p B C δ q] at hR
  rw [← hL,← hR,hBase,smul_smul,smul_smul,mul_comm]

/-- The portion of the two longitudinal windows common to the centered
horocycle parameter at two corresponding chart points. -/
def commonHorocyclePlaqueWindow (q₁ : B.domain p) (q₂ : C.domain p) : Set ℝ :=
  {r | r + q₁.val.2 ∈ B.longitudinal ∧ r + q₂.val.2 ∈ C.longitudinal}

omit [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
  [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
private theorem commonRelativePlaque_eq_window {q : leftCoords p B C δ} (hq : q ∈ leftDeckOverlap p B C δ) :
    let q₁ : B.domain p := ⟨leftCoordsInclusion p B C δ q,leftDeckOverlap_map p B C δ hq⟩
    let q₂ : C.domain p := ⟨rightCoordsInclusion p B C δ (deckCoordChange p B C δ q),hq.2⟩
    commonRelativePlaque p B C δ q = commonHorocyclePlaqueWindow p B C q₁ q₂ := by
  let e := deckCoordChange p B C δ
  let j := leftCoordsInclusion p B C δ
  let j' := rightCoordsInclusion p B C δ
  ext r
  let qL : leftCoords p B C δ := (q.1,r+q.2)
  have he : e qL = ((e q).1,r+(e q).2) := by
    apply Prod.ext
    · rfl
    · exact add_assoc r q.2 (horocycleRightOffset p (deckMatrix p B C δ) q.1)
  change j qL ∈ j '' leftDeckOverlap p B C δ ↔
    (r+q.2 ∈ B.longitudinal ∧ r+(e q).2 ∈ C.longitudinal)
  constructor
  · rintro ⟨w,hw,hEq⟩
    have heq : w = qL := (leftCoordsInclusion_open p B C δ).injective hEq
    subst w
    have hb : j qL ∈ B.domain p := hw.1
    have hc : j' (e qL) ∈ C.domain p := hw.2
    rw [he] at hc
    exact ⟨hb.2,hc.2⟩
  · intro hs
    refine ⟨qL,?_,rfl⟩
    constructor
    · exact ⟨hq.1.1,hs.1⟩
    · change j' (e qL) ∈ C.domain p
      rw [he]
      exact ⟨hq.2.1,hs.2⟩

private noncomputable def deckPointMap (q : leftCoords p B C δ) : SliceQuotient p :=
  arithmeticHorocycleChart p B.center (leftCoordsInclusion p B C δ q)

private noncomputable def deckImage : Set (SliceQuotient p) := range
  (fun q : leftDeckOverlap p B C δ => deckPointMap p B C δ q.val)

private theorem measurableSet_deckImage : MeasurableSet (deckImage p B C δ) :=
  (leftDeckEmbedding p B C δ).measurableSet_range

/-- At almost every point where two fixed arithmetic boxes meet, their
centered local laws agree projectively on their common plaque window. -/
theorem ae_arithmeticFlowboxLeaf_projective (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂ν, ∀ (q₁ : B.domain p) (q₂ : C.domain p),
      B.chart p q₁ = x → C.chart p q₂ = x →
      let μ := arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal
      let μ' := arithmeticFlowboxMeasure p ν C.center C.transverse C.longitudinal
      let V := commonHorocyclePlaqueWindow p B C q₁ q₂
      ∃ (c c' : ℝ≥0∞), 0 < c ∧ c ≠ ∞ ∧ 0 < c' ∧ c' ≠ ∞ ∧
        c' • (centeredHorizontalLeafMeasure μ q₁.val.1 q₁.val.2).restrict V =
          c • (centeredHorizontalLeafMeasure μ' q₂.val.1 q₂.val.2).restrict V := by
  let P (x : SliceQuotient p) := ∀ (q₁ : B.domain p) (q₂ : C.domain p),
      B.chart p q₁ = x → C.chart p q₂ = x →
      let μ := arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal
      let μ' := arithmeticFlowboxMeasure p ν C.center C.transverse C.longitudinal
      let V := commonHorocyclePlaqueWindow p B C q₁ q₂
      ∃ (c c' : ℝ≥0∞), 0 < c ∧ c ≠ ∞ ∧ 0 < c' ∧ c' ≠ ∞ ∧
        c' • (centeredHorizontalLeafMeasure μ q₁.val.1 q₁.val.2).restrict V =
          c • (centeredHorizontalLeafMeasure μ' q₂.val.1 q₂.val.2).restrict V
  have hP (d : (diagonal p).range) : ∀ᵐ x ∂(ν.restrict (deckImage p B C d)), P x := by
    have hMem : ∀ᵐ q ∂(leftDeckMeasure p B C d ν), q ∈ leftDeckOverlap p B C d :=
      ae_mem_embeddedCoordinateMeasure ν (leftDeckOverlap_open p B C d).measurableSet
    have hPoint : ∀ᵐ q ∂(leftDeckMeasure p B C d ν), P (deckPointMap p B C d q) := by
      filter_upwards [deckFlowboxLeaf_projective p B C d ν,hMem] with q hProj hq q₁ q₂ h₁ h₂
      let q₁' : B.domain p := ⟨leftCoordsInclusion p B C d q,leftDeckOverlap_map p B C d hq⟩
      let q₂' : C.domain p := ⟨rightCoordsInclusion p B C d (deckCoordChange p B C d q),hq.2⟩
      have hEq₁ : q₁ = q₁' := B.isOpenEmbedding.injective h₁
      have hEq₂ : q₂ = q₂' := C.isOpenEmbedding.injective <| h₂.trans
        (arithmeticHorocycleChart_deck_change p B.center C.center d q)
      subst q₁
      subst q₂
      rwa [commonRelativePlaque_eq_window p B C d hq] at hProj
    let j (q : leftDeckOverlap p B C d) := deckPointMap p B C d q.val
    let μD := ν.comap j
    have hPointSub : ∀ᵐ q ∂μD, P (j q) :=
      ae_of_ae_map measurable_subtype_coe.aemeasurable hPoint
    have hj : MeasurableEmbedding j := leftDeckEmbedding p B C d
    have hP' := hj.ae_map_iff.mpr hPointSub
    change ∀ᵐ x ∂((ν.comap j).map j), P x at hP'
    rwa [hj.map_comap] at hP'

  let : Countable ((diagonal p).range) := diagonal_range_countable p
  have hAll := ae_all_iff.2 (fun d : (diagonal p).range => (ae_restrict_iff' (measurableSet_deckImage p B C d)).mp (hP d))
  filter_upwards [hAll] with x hx q₁ q₂ h₁ h₂
  obtain ⟨d,z,hz,hQ⟩ := exists_rightTransition_of_eq_arithmeticHorocycleChart p B.center C.center
    q₁.val q₂.val (h₁.trans h₂.symm)
  let q : leftCoords p B C d := (z,q₁.val.2)
  have hL : leftCoordsInclusion p B C d q = q₁.val := Prod.ext hz rfl
  have hR : rightCoordsInclusion p B C d (deckCoordChange p B C d q) = q₂.val := hQ
  have hq : q ∈ leftDeckOverlap p B C d := by
    change leftCoordsInclusion p B C d q ∈ B.domain p ∧
      rightCoordsInclusion p B C d (deckCoordChange p B C d q) ∈ C.domain p
    rw [hL,hR]
    exact ⟨q₁.property,q₂.property⟩
  have hImg : x ∈ deckImage p B C d := by
    refine ⟨⟨q,hq⟩,?_⟩
    change arithmeticHorocycleChart p B.center (leftCoordsInclusion p B C d q) = x
    rw [hL]
    exact h₁
  exact hx d hImg q₁ q₂ h₁ h₂

end Bugeaud

end

/- BugeaudCountableHorocycleAtlas -/
section

/- A countable family of arithmetic horocycle charts witnesses arbitrary
longitudinal windows almost everywhere. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter MeasureTheory Set Topology
open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]

/-- The selected chart contains the entire horocycle segment of relative
parameters between `-r` and `r` at the chosen point. -/
def windowFits (B : ArithmeticHorocycleFlowbox p) (q : B.domain p) (r : ℝ) : Prop :=
  Ioo (q.val.2-r) (q.val.2+r) ⊆ B.longitudinal

/-- A compactly supported cone probability admits a countable collection
of flow boxes with arbitrarily large windows at almost every point. -/
theorem exists_countable_horocycle_atlas
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1) :
    ∃ B : Set (ArithmeticHorocycleFlowbox p), B.Countable ∧
      ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∀ n : ℕ,
        ∃ V ∈ B, ∃ q : V.domain p, V.chart p q = x ∧ windowFits p V q (n+1 : ℝ) := by
  let : PolishSpace (SliceQuotient p) := sliceQuotient_polish p
  let Q := {i : ArithmeticHorocycleFlowbox p × ℝ × ℝ // Ioo i.2.1 i.2.2 ⊆ i.1.longitudinal}
  let Part (n : ℕ) (i : Q) : Set (i.val.1.domain p) :=
    {q | i.val.2.1+(n+1 : ℝ) < q.val.2 ∧ q.val.2 < i.val.2.2-(n+1 : ℝ)}
  let U (n : ℕ) (i : Q) := i.val.1.chart p '' Part n i
  have hU (n : ℕ) (i : Q) : IsOpen (U n i) := by
    apply i.val.1.isOpenEmbedding.isOpenMap
    have hc : Continuous (fun q : i.val.1.domain p => q.val.2) := continuous_snd.comp continuous_subtype_val
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hSingle (x : SliceQuotient p) (n : ℕ) (hX : HasHorocyclePlaqueWindow p (n+2 : ℝ) x) :
      x ∈ ⋃ i, U n i := by
    obtain ⟨g,V,I,z,t,hV,hI,hz,ht,hWin,hx,hEmb⟩ := hX
    let B : ArithmeticHorocycleFlowbox p := ⟨g,V,I,hV,hI,hEmb⟩
    let i : Q := ⟨(B,t-(n+2 : ℝ),t+(n+2 : ℝ)),hWin⟩
    refine mem_iUnion.mpr ⟨i,⟨⟨(z,t),hz,ht⟩,?_ ,hx⟩⟩
    change t-(n+2 : ℝ)+(n+1 : ℝ) < t ∧ t < t+(n+2 : ℝ)-(n+1 : ℝ)
    exact ⟨by linarith,by linarith⟩
  have hCover (n : ℕ) : ∃ C : Set Q, C.Countable ∧ (⋃ i, U n i) ⊆ ⋃ i ∈ C, U n i :=
    (HereditarilyLindelofSpace.isLindelof (⋃ i, U n i)).elim_countable_subcover (U n) (hU n) subset_rfl
  choose C hC hSub using hCover
  let B : Set (ArithmeticHorocycleFlowbox p) := ⋃ n, (fun i : Q => i.val.1) '' C n
  have hB : B.Countable := Set.countable_iUnion (fun n => (hC n).image _)
  refine ⟨B,hB,?_⟩
  filter_upwards [ae_arbitrarily_large_horocyclePlaqueWindow p ν hCone hK hνK] with x hx n
  obtain ⟨i,hi,q,hq,hX⟩ := mem_iUnion₂.mp (hSub n (hSingle x n (hx (n+2 : ℝ))))
  refine ⟨i.val.1,mem_iUnion.mpr ⟨n,⟨i,hi,rfl⟩⟩,q,hX,?_⟩
  intro t ht
  exact i.property ⟨by linarith [hq.1,ht.1],by linarith [hq.2,ht.2]⟩

end Bugeaud

end

/- BugeaudProjectiveLeafGluing -/
section

/- Projectively compatible finite measures on expanding plaques define
one locally finite measure after normalization on the initial plaque. -/

namespace Bugeaud

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- A projective family on an increasing measurable exhaustion glues
uniquely after fixing the mass of its first member to one. -/
theorem existsUnique_measure_of_projective_exhaustion {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (I : ℕ → Set X) (hI : ∀ n, MeasurableSet (I n)) (hInc : Monotone I)
    (hCover : (⋃ n, I n) = univ)
    (hCompact : ∀ K : Set X, IsCompact K → ∃ n, K ⊆ I n)
    (ν : ℕ → ProbabilityMeasure X)
    (hPos : ∀ n, (ν n : Measure X) (I 0) ≠ 0)
    (hCompat : ∀ n m, n ≤ m →
      (ν m : Measure X).restrict (I n) = (ν m : Measure X) (I n) • (ν n : Measure X)) :
    ∃! μ : Measure X, IsFiniteMeasureOnCompacts μ ∧ μ (I 0) = 1 ∧
      ∀ n, μ.restrict (I n) = ((ν n : Measure X) (I 0))⁻¹ • (ν n : Measure X) := by
  let normalized (n : ℕ) : Measure X := ((ν n : Measure X) (I 0))⁻¹ • (ν n : Measure X)
  have hFin (n : ℕ) : IsFiniteMeasure (normalized n) :=
    (ν n : Measure X).smul_finite (ENNReal.inv_ne_top.mpr (hPos n))
  have hNormalized (n m : ℕ) (h : n ≤ m) : (normalized m).restrict (I n) = normalized n := by
    change ((((ν m : Measure X) (I 0))⁻¹) • (ν m : Measure X)).restrict (I n) = _
    rw [Measure.restrict_smul,hCompat n m h,smul_smul]
    have hMass := congrArg (fun μ : Measure X => μ (I 0)) (hCompat n m h)
    change ((ν m : Measure X).restrict (I n)) (I 0) =
      ((ν m : Measure X) (I n) • (ν n : Measure X)) (I 0) at hMass
    rw [Measure.restrict_eq_self _ (hInc (Nat.zero_le n)),Measure.smul_apply,smul_eq_mul] at hMass
    have he : ((ν m : Measure X) (I 0))⁻¹ * (ν m : Measure X) (I n) =
        ((ν n : Measure X) (I 0))⁻¹ := by
      apply (ENNReal.mul_left_inj (hPos n) (measure_ne_top (ν n : Measure X) _)).mp
      rw [mul_assoc,← hMass,ENNReal.inv_mul_cancel (hPos m) (measure_ne_top (ν m : Measure X) _),
        ENNReal.inv_mul_cancel (hPos n) (measure_ne_top (ν n : Measure X) _)]
    rw [he]
  let D := disjointed I
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hI n
  have hDU : (⋃ n, D n) = univ := iUnion_disjointed.trans hCover
  let μ := Measure.sum (fun n => (normalized n).restrict (D n))
  have hRestr (N : ℕ) : μ.restrict (I N) = normalized N := by
    have hEq (n : ℕ) : ((normalized n).restrict (D n)).restrict (I N) =
        ((normalized N).restrict (D n)).restrict (I N) := by
      rw [Measure.restrict_restrict (hI N),Measure.restrict_restrict (hI N)]
      by_cases h : n ≤ N
      · have hs : I N ∩ D n ⊆ I n := inter_subset_right.trans (disjointed_subset I n)
        exact (Measure.restrict_congr_mono hs ((hNormalized n N h).trans (hNormalized n n le_rfl).symm)).symm
      · have hs : I N ∩ D n = ∅ := by
          change I N ∩ disjointed I n = ∅
          rw [disjointed_eq_inter_compl]
          apply eq_empty_iff_forall_notMem.2
          intro x hx
          exact (mem_iInter₂.mp hx.2.2 N (lt_of_not_ge h)) hx.1
        rw [hs,Measure.restrict_empty,Measure.restrict_empty]
    change (Measure.sum (fun n => (normalized n).restrict (D n))).restrict (I N) = normalized N
    rw [Measure.restrict_sum _ (hI N)]
    simp_rw [hEq]
    rw [← Measure.restrict_sum _ (hI N),← Measure.restrict_iUnion (disjoint_disjointed I) hD,
      hDU,Measure.restrict_univ,hNormalized N N le_rfl]
  have hLoc : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    obtain ⟨n,hn⟩ := hCompact K hK
    let : IsFiniteMeasure (normalized n) := hFin n
    rw [← Measure.restrict_eq_self μ hn,hRestr]
    exact measure_lt_top _ _
  have hNorm : μ (I 0) = 1 := by
    rw [← Measure.restrict_eq_self μ (Subset.rfl : I 0 ⊆ I 0),hRestr]
    change (((ν 0 : Measure X) (I 0))⁻¹ • (ν 0 : Measure X)) (I 0) = 1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (hPos 0) (measure_ne_top (ν 0 : Measure X) _)]
  refine ⟨μ,⟨hLoc,hNorm,hRestr⟩,fun η hη => ?_⟩
  have h := Measure.restrict_iUnion_congr.2 (fun n => (hη.2.2 n).trans (hRestr n).symm)
  rwa [hCover,Measure.restrict_univ,Measure.restrict_univ] at h

end Bugeaud

end

/- BugeaudGlobalHorocycleLaw -/
section

/- Locally finite horocycle measures obtained by combining the compatible
plaque laws of a countable expanding arithmetic atlas. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- The probability in a flow box, measured in relative horocycle time. -/
noncomputable abbrev localHorocycleLaw (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (B : ArithmeticHorocycleFlowbox p) (q : B.domain p) : Measure ℝ :=
  centeredHorizontalLeafMeasure (arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal)
    q.val.1 q.val.2

/-- At almost every point in a fixed box, the normalized local law contains
its base point in its support. -/
theorem ae_localHorocycleLaw_zero_support (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (B : ArithmeticHorocycleFlowbox p) :
    ∀ᵐ x ∂ν, ∀ q : B.domain p, B.chart p q = x → 0 ∈ (localHorocycleLaw p ν B q).support := by
  let j : B.domain p → SliceQuotient p := B.chart p
  have hj : MeasurableEmbedding j := B.isOpenEmbedding.measurableEmbedding
  let μ := ν.comap j
  have hCoord : ∀ᵐ q ∂μ, 0 ∈ (localHorocycleLaw p ν B q).support :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable <|
      centeredHorizontalLeafMeasure_ae_zero_mem_support (arithmeticFlowboxMeasure p ν B.center
        B.transverse B.longitudinal)
  have hUnique : ∀ᵐ q ∂μ, ∀ q' : B.domain p, j q' = j q → 0 ∈ (localHorocycleLaw p ν B q').support := by
    filter_upwards [hCoord] with q hq q' he
    rwa [hj.injective he]
  have hImg : ∀ᵐ x ∂((ν.comap j).map j), ∀ q : B.domain p, j q = x →
      0 ∈ (localHorocycleLaw p ν B q).support := hj.ae_map_iff.mpr hUnique
  rw [hj.map_comap,ae_restrict_iff' hj.measurableSet_range] at hImg
  filter_upwards [hImg] with x hx q hq
  exact hx ⟨q,hq⟩ q hq

private theorem smul_eq_mass_smul_normalized {X : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    [IsFiniteMeasure μ] (E : Set X) (hμ : μ E ≠ 0) {a b : ℝ≥0∞}
    (ha : a ≠ 0) (ha' : a ≠ ∞) (h : b • μ = a • ξ) :
    ξ = ξ E • ((μ E)⁻¹ • μ) := by
  have hEq : ξ = (a⁻¹*b) • μ := by
    have H := congrArg (fun m : Measure X => a⁻¹ • m) h
    change a⁻¹ • (b • μ) = a⁻¹ • (a • ξ) at H
    rw [smul_smul,smul_smul,ENNReal.inv_mul_cancel ha ha',one_smul] at H
    exact H.symm
  have hMass := congrArg (fun m : Measure X => m E) hEq
  change ξ E = ((a⁻¹*b) • μ) E at hMass
  rw [Measure.smul_apply,smul_eq_mul] at hMass
  rw [hMass,smul_smul,mul_assoc,ENNReal.mul_inv_cancel hμ (measure_ne_top μ _),mul_one]
  exact hEq

private noncomputable def restrictHorocycleProbability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (hA : μ A ≠ 0) : ProbabilityMeasure X :=
  ⟨(μ A)⁻¹ • μ.restrict A,⟨by
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hA (measure_ne_top μ A)]⟩⟩

/-- A chart collection witnesses every integer-sized relative window at a point. -/
def HasHorocycleWindowsOn (A : Set (ArithmeticHorocycleFlowbox p)) (x : SliceQuotient p) : Prop :=
  ∀ n : ℕ, ∃ B ∈ A, ∃ q : B.domain p, B.chart p q = x ∧ windowFits p B q (n+1 : ℝ)

/-- The locally finite, normalized law determined by the centered plaque
probabilities of a chart collection at one point. -/
def IsAtlasHorocycleLaw (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (x : SliceQuotient p) (law : Measure ℝ) : Prop :=
  IsFiniteMeasureOnCompacts law ∧ law (Ioo (-1 : ℝ) 1) = 1 ∧ 0 ∈ law.support ∧
    ∀ (n : ℕ) (B : ArithmeticHorocycleFlowbox p), B ∈ A →
      ∀ q : B.domain p, B.chart p q = x → windowFits p B q (n+1 : ℝ) →
        let η := localHorocycleLaw p ν B q
        law.restrict (Ioo (-(n+1 : ℝ)) (n+1 : ℝ)) =
          (η (Ioo (-1 : ℝ) 1))⁻¹ • η.restrict (Ioo (-(n+1 : ℝ)) (n+1 : ℝ))

/-- A countable atlas witnessing arbitrarily large windows determines a
locally finite normalized leaf measure at almost every point. -/
theorem ae_exists_locallyFinite_horocycleLaw_on_atlas
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (hWin : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x) :
    ∀ᵐ x ∂ν, ∃ law : Measure ℝ, IsAtlasHorocycleLaw p ν A x law := by
  classical
  let T := A
  let : Countable T := hA.to_subtype
  have hAE₁ := ae_all_iff.2 (fun i : T => ae_localHorocycleLaw_zero_support p ν i.val)
  have hAE₂ := ae_all_iff.2 (fun (i : T) => ae_all_iff.2 (fun (j : T) =>
    ae_arithmeticFlowboxLeaf_projective p i.val j.val ν))
  filter_upwards [hWin,hAE₁,hAE₂] with x hx hSupport hAgree
  choose B hB q hq hFit using hx
  let I (n : ℕ) := Ioo (-(n+1 : ℝ)) (n+1 : ℝ)
  have hI (n : ℕ) : MeasurableSet (I n) := isOpen_Ioo.measurableSet
  have hInc : Monotone I := by
    intro n m hnm
    have he : (n : ℝ)+1 ≤ (m : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact Ioo_subset_Ioo (neg_le_neg he) he
  have hZero (n : ℕ) : (0 : ℝ) ∈ I n := ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by positivity⟩
  have hCover : (⋃ n, I n) = univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    refine ⟨n,?_⟩
    exact abs_lt.mp (hn.trans (by linarith))
  have hComp (F : Set ℝ) (hF : IsCompact F) : ∃ n, F ⊆ I n := by
    obtain ⟨r,hr⟩ := hF.isBounded.subset_ball (0 : ℝ)
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨n,fun t ht => ?_⟩
    have he := hr ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at he
    exact abs_lt.mp (he.trans (hn.trans (by linarith)))
  let L (n : ℕ) := localHorocycleLaw p ν (B n) (q n)
  have hSupp (n : ℕ) : 0 ∈ (L n).support := hSupport ⟨B n,hB n⟩ (q n) (hq n)
  have hMass (m n : ℕ) : L m (I n) ≠ 0 :=
    ((mem_support_iff_forall 0).mp (hSupp m) (I n) (isOpen_Ioo.mem_nhds (hZero n))).ne'
  let P (n : ℕ) : ProbabilityMeasure ℝ := restrictHorocycleProbability (L n) (I n) (hMass n n)
  have hSub (n m : ℕ) (hnm : n ≤ m) : I n ⊆ commonHorocyclePlaqueWindow p (B n) (B m) (q n) (q m) := by
    intro r hr
    have hr' := hInc hnm hr
    exact ⟨hFit n ⟨by linarith [hr.1],by linarith [hr.2]⟩,
      hFit m ⟨by linarith [hr'.1],by linarith [hr'.2]⟩⟩
  have hCompatible (n m : ℕ) (hnm : n ≤ m) :
      (P m : Measure ℝ).restrict (I n) = (P m : Measure ℝ) (I n) • (P n : Measure ℝ) := by
    obtain ⟨c,c',hc,hcf,hc',hcf',hEq⟩ := hAgree ⟨B n,hB n⟩ ⟨B m,hB m⟩ (q n) (q m) (hq n) (hq m)
    have he := congrArg (fun η : Measure ℝ => η.restrict (I n)) hEq
    rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_restrict_of_subset (hSub n m hnm),
      Measure.restrict_restrict_of_subset (hSub n m hnm)] at he
    have hPos : (L n).restrict (I n) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]
      exact hMass n n
    have he' := smul_eq_mass_smul_normalized univ hPos hc.ne' hcf he
    rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ] at he'
    change (((L m (I m))⁻¹) • (L m).restrict (I m)).restrict (I n) =
      (((L m (I m))⁻¹) • (L m).restrict (I m)) (I n) • ((L n (I n))⁻¹ • (L n).restrict (I n))
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset (hInc hnm),
      Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (hInc hnm),he',smul_smul]
  have hPpos (n : ℕ) : (P n : Measure ℝ) (I 0) ≠ 0 := by
    change ((L n (I n))⁻¹ • (L n).restrict (I n)) (I 0) ≠ 0
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (hInc (Nat.zero_le n))]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hMass n 0)
  obtain ⟨μ,⟨hμ,hNorm,hRes⟩,_⟩ := existsUnique_measure_of_projective_exhaustion I hI hInc hCover hComp P hPpos hCompatible
  have hI0 : I 0 = Ioo (-1 : ℝ) 1 := by simp [I]
  refine ⟨μ,hμ,hI0 ▸ hNorm,?_,?_⟩
  ·
    apply (mem_support_iff_forall 0).mpr
    intro U hU
    let V := U ∩ I 0
    have hV : V ∈ 𝓝 (0 : ℝ) := inter_mem hU (isOpen_Ioo.mem_nhds (hZero 0))
    have hLV : 0 < L 0 V := (mem_support_iff_forall 0).mp (hSupp 0) V hV
    have hμV : 0 < μ V := by
      rw [← Measure.restrict_eq_self μ (inter_subset_right : V ⊆ I 0),hRes]
      change 0 < (((P 0 : Measure ℝ) (I 0))⁻¹ • ((L 0 (I 0))⁻¹ • (L 0).restrict (I 0))) V
      rw [smul_smul,Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (inter_subset_right : V ⊆ I 0)]
      exact ENNReal.mul_pos (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
        (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))) hLV.ne'
    exact hμV.trans_le (measure_mono inter_subset_left)
  · intro n V hV z hVz hVFit
    let L' := localHorocycleLaw p ν V z
    let R := I n
    let E := I 0
    have hER : E ⊆ R := hInc (Nat.zero_le n)
    have hVsub : R ⊆ commonHorocyclePlaqueWindow p (B n) V (q n) z := by
      intro r hr
      exact ⟨hFit n ⟨by linarith [hr.1],by linarith [hr.2]⟩,
        hVFit ⟨by linarith [hr.1],by linarith [hr.2]⟩⟩
    obtain ⟨c,c',hc,hcf,hc',hcf',hEq⟩ := hAgree ⟨B n,hB n⟩ ⟨V,hV⟩ (q n) z (hq n) hVz
    have he := congrArg (fun η : Measure ℝ => η.restrict R) hEq
    rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_restrict_of_subset hVsub,
      Measure.restrict_restrict_of_subset hVsub] at he
    have hZpos : 0 ∈ L'.support := hSupport ⟨V,hV⟩ z hVz
    have hZmass : L' E ≠ 0 :=
      ((mem_support_iff_forall 0).mp hZpos E (isOpen_Ioo.mem_nhds (hZero 0))).ne'
    have hLpos : ((L n).restrict R) E ≠ 0 := by
      rw [Measure.restrict_eq_self _ hER]
      exact hMass n 0
    have hNorm' := smul_eq_mass_smul_normalized E hLpos hc.ne' hcf he
    rw [Measure.restrict_eq_self _ hER,Measure.restrict_eq_self _ hER] at hNorm'
    have hPval : (P n : Measure ℝ) E = (L n R)⁻¹ * L n E := by
      change (((L n R)⁻¹) • (L n).restrict R) E = _
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ hER]
    have hcEq : ((P n : Measure ℝ) E)⁻¹ * (L n R)⁻¹ = (L n E)⁻¹ := by
      apply (ENNReal.mul_left_inj (hMass n 0) (measure_ne_top (L n) E)).mp
      rw [mul_assoc,← hPval,ENNReal.inv_mul_cancel (hPpos n) (measure_ne_top (P n : Measure ℝ) E),
        ENNReal.inv_mul_cancel (hMass n 0) (measure_ne_top (L n) E)]
    rw [← hI0]
    change μ.restrict R = (L' E)⁻¹ • L'.restrict R
    rw [hRes n]
    change ((P n : Measure ℝ) E)⁻¹ • ((L n R)⁻¹ • (L n).restrict R) = _
    rw [smul_smul,hcEq,hNorm',smul_smul,ENNReal.inv_mul_cancel hZmass (measure_ne_top L' E),one_smul]

omit [BorelSpace (SliceQuotient p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
/-- The normalized global law is unique at a point where the atlas
contains arbitrarily large windows. -/
theorem IsAtlasHorocycleLaw.unique (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (x : SliceQuotient p)
    (hWin : HasHorocycleWindowsOn p A x) {μ ξ : Measure ℝ}
    (hμ : IsAtlasHorocycleLaw p ν A x μ) (hξ : IsAtlasHorocycleLaw p ν A x ξ) : μ = ξ := by
  let I (n : ℕ) := Ioo (-(n+1 : ℝ)) (n+1 : ℝ)
  have hCover : (⋃ n, I n) = univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  have hR (n : ℕ) : μ.restrict (I n) = ξ.restrict (I n) := by
    obtain ⟨B,hB,q,hq,hFit⟩ := hWin n
    exact (hμ.2.2.2 n B hB q hq hFit).trans (hξ.2.2.2 n B hB q hq hFit).symm
  have h := Measure.restrict_iUnion_congr.2 hR
  rwa [hCover,Measure.restrict_univ,Measure.restrict_univ] at h


/-- The global law and any chart law agree up to a finite positive scalar
on every finite window contained in the chart, including radii below one. -/
theorem ae_atlasHorocycleLaw_agrees_on_box (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable) (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x)) :
    ∀ᵐ x ∂ν, ∀ (B : ArithmeticHorocycleFlowbox p), B ∈ A →
      ∀ q : B.domain p, B.chart p q = x → ∀ r : ℝ, windowFits p B q r →
        ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
          (law x).restrict (Ioo (-r) r) =
            d • (localHorocycleLaw p ν B q).restrict (Ioo (-r) r) := by
  let T := A
  let : Countable T := hA.to_subtype
  have hAE₁ := ae_all_iff.2 (fun i : T => ae_localHorocycleLaw_zero_support p ν i.val)
  have hAE₂ := ae_all_iff.2 (fun (i : T) => ae_all_iff.2 (fun (j : T) =>
    ae_arithmeticFlowboxLeaf_projective p i.val j.val ν))
  filter_upwards [hGood,hAE₁,hAE₂] with x hx hSupp hAgree B hB q hq r hFit
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨C,hC,z,hz,hWide⟩ := hx.1 n
  let R := Ioo (-r) r
  let I := Ioo (-(n+1 : ℝ)) (n+1 : ℝ)
  let η := localHorocycleLaw p ν C z
  let ξ := localHorocycleLaw p ν B q
  let E := Ioo (-1 : ℝ) 1
  have hRI : R ⊆ I := Ioo_subset_Ioo (by linarith) (by linarith)
  have hRC : R ⊆ commonHorocyclePlaqueWindow p C B z q := by
    intro t ht
    have ht' := hRI ht
    exact ⟨hWide ⟨by linarith [ht'.1],by linarith [ht'.2]⟩,
      hFit ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  obtain ⟨c,c',hc,hcf,hc',hcf',hEq⟩ := hAgree ⟨C,hC⟩ ⟨B,hB⟩ z q hz hq
  have hR := congrArg (fun μ : Measure ℝ => μ.restrict R) hEq
  rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_restrict_of_subset hRC,
    Measure.restrict_restrict_of_subset hRC] at hR
  have hR' := congrArg (fun μ : Measure ℝ => c'⁻¹ • μ) hR
  change c'⁻¹ • (c' • η.restrict R) = c'⁻¹ • (c • ξ.restrict R) at hR'
  rw [smul_smul,smul_smul,ENNReal.inv_mul_cancel hc'.ne' hcf',one_smul] at hR'
  have hBase := hx.2.2.2.2 n C hC z hz hWide
  have hBase' := congrArg (fun μ : Measure ℝ => μ.restrict R) hBase
  change ((law x).restrict I).restrict R = ((η E)⁻¹ • η.restrict I).restrict R at hBase'
  rw [Measure.restrict_restrict_of_subset hRI,Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hRI] at hBase'
  have hη : η E ≠ 0 := ((mem_support_iff_forall 0).mp (hSupp ⟨C,hC⟩ z hz) E
    (isOpen_Ioo.mem_nhds ⟨by norm_num,by norm_num⟩)).ne'
  let d := (η E)⁻¹*(c'⁻¹*c)
  have hd : 0 < d := ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top η _))
    (mul_ne_zero (ENNReal.inv_ne_zero.mpr hcf') hc.ne')
  have hd' : d ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hη)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc'.ne') hcf)
  refine ⟨d,hd,hd',?_⟩
  change (law x).restrict R = d • ξ.restrict R
  rw [hBase',hR',smul_smul]

end Bugeaud

end

/- BugeaudHorocycleNormalizerCovariance -/
section

/- Moving arithmetic flow boxes by the diagonal and p-adic normalizers
and the resulting centered local leaf covariances. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

variable (p : ℕ) [Fact p.Prime]

/-- The arithmetic flow box obtained by left translating by the specified
real diagonal and p-adic factors. -/
noncomputable def ArithmeticHorocycleFlowbox.normalizerTranslate (B : ArithmeticHorocycleFlowbox p)
    (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p])) : ArithmeticHorocycleFlowbox p := by
  let h : Ambient p := (diag2 a ha,b)
  let F := horocycleTransverseNormalizer p a ha b
  let L := Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  let U := F '' B.transverse
  let I := L '' B.longitudinal
  let E := F.prodCongr L
  have he : E '' B.domain p = U ×ˢ I := prodMap_image_prod _ _ _ _
  let e : B.domain p ≃ₜ (U ×ˢ I : Set (ArithmeticHorocycleTransverse p × ℝ)) :=
    (E.image _).trans (Homeomorph.setCongr he)
  refine ⟨h*B.center,U,I,F.isOpenMap _ B.transverse_open,L.isOpenMap _ B.longitudinal_open,?_⟩
  let f (q : U ×ˢ I) := h • B.chart p (e.symm q)
  have hf : IsOpenEmbedding f := (Homeomorph.smul h).isOpenEmbedding.comp
    (B.isOpenEmbedding.comp e.symm.isOpenEmbedding)
  have hEq : f = fun q => arithmeticHorocycleChart p (h*B.center) q.val := by
    funext q
    have heq : E (e.symm q).val = q.val := congrArg Subtype.val (e.apply_symm_apply q)
    change h • arithmeticHorocycleChart p B.center (e.symm q).val = _
    rw [← heq]
    exact arithmeticHorocycleChart_normalizer p a ha b B.center (e.symm q).val.1 (e.symm q).val.2
  rwa [hEq] at hf

/-- The normalizer changes the longitudinal coordinate by multiplication by `a²`. -/
noncomputable def ArithmeticHorocycleFlowbox.normalizerTranslateCoord (B : ArithmeticHorocycleFlowbox p)
    (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p])) (q : B.domain p) :
    (B.normalizerTranslate p a ha b).domain p :=
  ⟨(horocycleTransverseNormalizer p a ha b q.val.1,a^2*q.val.2),
    ⟨q.val.1,q.property.1,rfl⟩,⟨q.val.2,q.property.2,rfl⟩⟩

/-- The transformed chart coordinates give the translated quotient point. -/
theorem ArithmeticHorocycleFlowbox.normalizerTranslateCoord_chart (B : ArithmeticHorocycleFlowbox p)
    (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p])) (q : B.domain p) :
    (B.normalizerTranslate p a ha b).chart p (B.normalizerTranslateCoord p a ha b q) =
      ((diag2 a ha,b) : Ambient p) • B.chart p q :=
  (arithmeticHorocycleChart_normalizer p a ha b B.center q.val.1 q.val.2).symm

/-- The translated chart widens or shrinks its window by the longitudinal scale. -/
theorem ArithmeticHorocycleFlowbox.normalizerTranslateCoord_window (B : ArithmeticHorocycleFlowbox p)
    (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p])) (q : B.domain p) {r : ℝ}
    (hFit : windowFits p B q r) :
    windowFits p (B.normalizerTranslate p a ha b) (B.normalizerTranslateCoord p a ha b q) (a^2*r) := by
  intro t ht
  have hsq : 0 < a^2 := sq_pos_of_ne_zero ha
  have ht' : t/a^2 ∈ Ioo (q.val.2-r) (q.val.2+r) := by
    change a^2*q.val.2-a^2*r < t ∧ t < a^2*q.val.2+a^2*r at ht
    exact ⟨(lt_div_iff₀ hsq).2 (by linarith [ht.1]),(div_lt_iff₀ hsq).2 (by linarith [ht.2])⟩
  refine ⟨t/a^2,hFit ht',?_⟩
  change a^2*(t/a^2) = t
  field_simp

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- At almost every point in a fixed chart, the corresponding normalized
probabilities differ by pure longitudinal dilation under an invariant normalizer. -/
theorem ae_normalizerTranslate_localHorocycleLaw (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (B : ArithmeticHorocycleFlowbox p) (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p]))
    (hν : MeasurePreserving (fun x : SliceQuotient p => ((diag2 a ha,b) : Ambient p) • x) ν ν) :
    ∀ᵐ x ∂ν, ∀ q : B.domain p, B.chart p q = x →
      localHorocycleLaw p ν (B.normalizerTranslate p a ha b) (B.normalizerTranslateCoord p a ha b q) =
        (localHorocycleLaw p ν B q).map (fun s : ℝ => a^2*s) := by
  let B' := B.normalizerTranslate p a ha b
  let F := horocycleTransverseNormalizer p a ha b
  let L := Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  have hDom : (Prod.map F (fun s : ℝ => a^2*s)) ⁻¹' (B'.domain p) = B.domain p := by
    change (Prod.map F L) ⁻¹' ((F '' B.transverse) ×ˢ (L '' B.longitudinal)) = _
    rw [preimage_prod_map_prod,F.injective.preimage_image,L.injective.preimage_image]
  have hCov := arithmeticFlowboxLeaf_normalizer p ν a ha b hν B.center
    B.transverse B'.transverse B.longitudinal B'.longitudinal B.isOpenEmbedding B'.isOpenEmbedding hDom
  let j : B.domain p → SliceQuotient p := B.chart p
  have hj : MeasurableEmbedding j := B.isOpenEmbedding.measurableEmbedding
  let μ := ν.comap j
  have hCoord : ∀ᵐ q ∂μ, localHorocycleLaw p ν B' (B.normalizerTranslateCoord p a ha b q) =
        (localHorocycleLaw p ν B q).map (fun s : ℝ => a^2*s) := by
    have H := ae_of_ae_map measurable_subtype_coe.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable hCov)
    exact H.mono fun q hq => hq q.val.2
  have hUnique : ∀ᵐ q ∂μ, ∀ q' : B.domain p, j q' = j q →
      localHorocycleLaw p ν B' (B.normalizerTranslateCoord p a ha b q') =
        (localHorocycleLaw p ν B q').map (fun s : ℝ => a^2*s) := by
    filter_upwards [hCoord] with q hq q' he
    rwa [hj.injective he]
  have hImg : ∀ᵐ x ∂((ν.comap j).map j), ∀ q : B.domain p, j q = x →
      localHorocycleLaw p ν B' (B.normalizerTranslateCoord p a ha b q) =
        (localHorocycleLaw p ν B q).map (fun s : ℝ => a^2*s) := hj.ae_map_iff.mpr hUnique
  rw [hj.map_comap,ae_restrict_iff' hj.measurableSet_range] at hImg
  filter_upwards [hImg] with x hx q hq
  exact hx ⟨q,hq⟩ q hq

end Bugeaud

end

/- BugeaudHorocycleLawMeasurability -/
section

/- Measurable evaluations of the globally glued horocycle measures. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

/-- The probability of a measurable set with a moving section is jointly
measurable in the transverse coordinate and the longitudinal base point. -/
theorem measurable_centeredHorizontalLeafMeasure_apply_sections
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] (f : X → Z × ℝ) (hf : Measurable f)
    {D : Set (X × ℝ)} (hD : MeasurableSet D) :
    Measurable (fun x => centeredHorizontalLeafMeasure ν (f x).1 (f x).2 (Prod.mk x ⁻¹' D)) := by
  let κ : Kernel X ℝ := (horizontalLeafKernel ν).comap (Prod.fst ∘ f) (measurable_fst.comp hf)
  have hM : Measurable (fun q : X × ℝ => (q.1,q.2-(f q.1).2)) :=
    measurable_fst.prodMk (measurable_snd.sub (measurable_snd.comp (hf.comp measurable_fst)))
  have he (x : X) : centeredHorizontalLeafMeasure ν (f x).1 (f x).2 (Prod.mk x ⁻¹' D) =
      κ x (Prod.mk x ⁻¹' ((fun q : X × ℝ => (q.1,q.2-(f q.1).2)) ⁻¹' D)) :=
    Measure.map_apply (measurable_id.sub_const (f x).2) (measurable_prodMk_left hD)
  simp_rw [he]
  exact Kernel.measurable_kernel_prodMk_left (hM hD)

/-- The probability of a fixed recentered set is jointly measurable in
the two chart coordinates. -/
theorem measurable_centeredHorizontalLeafMeasure_apply {Z : Type*} [MeasurableSpace Z]
    (ν : Measure (Z × ℝ)) [IsFiniteMeasure ν] {D : Set ℝ} (hD : MeasurableSet D) :
    Measurable (fun q : Z × ℝ => centeredHorizontalLeafMeasure ν q.1 q.2 D) :=
  measurable_centeredHorizontalLeafMeasure_apply_sections ν id measurable_id
    (measurable_snd hD)

variable (p : ℕ) [Fact p.Prime]

private theorem isClosed_windowFits (B : ArithmeticHorocycleFlowbox p) (r : ℝ) :
    IsClosed {q : B.domain p | windowFits p B q r} := by
  have he : {q : B.domain p | windowFits p B q r} =
      ⋂ y : (B.longitudinalᶜ : Set ℝ), {q : B.domain p | r ≤ |y.val-q.val.2|} := by
    ext q
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro hWindow y
      by_contra! hNot
      have hy : y.val ∈ Ioo (q.val.2-r) (q.val.2+r) := by
        have he := abs_lt.mp hNot
        exact ⟨by linarith [he.1],by linarith [he.2]⟩
      exact y.property (hWindow hy)
    · intro h y hy
      by_contra! hNot
      have hAbs : |y-q.val.2| < r := abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact (not_lt_of_ge (h ⟨y,hNot⟩)) hAbs
  rw [he]
  exact isClosed_iInter fun y => isClosed_le continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_subtype_val)).abs

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- The evaluations of any version of the atlas horocycle laws are
measurable up to a null set. -/
theorem aemeasurable_atlasHorocycleLaw_apply_sections (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable) (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    {D : Set (SliceQuotient p × ℝ)} (hD : MeasurableSet D) :
    AEMeasurable (fun x => law x (Prod.mk x ⁻¹' D)) ν := by
  let T := {B : ArithmeticHorocycleFlowbox p | B ∈ A ∧ Nonempty (B.domain p)}
  let : Countable T := (hA.mono (show T ⊆ A from fun _ h => h.1)).to_subtype
  let e (i : T) : i.val.domain p → SliceQuotient p := i.val.chart p
  have he (i : T) : MeasurableEmbedding (e i) := i.val.isOpenEmbedding.measurableEmbedding
  let q (i : T) : SliceQuotient p → i.val.domain p := by
    let : Nonempty (i.val.domain p) := i.property.2
    exact (he i).invFun
  have hq (i : T) : Measurable (q i) := by
    let : Nonempty (i.val.domain p) := i.property.2
    exact (he i).measurable_invFun
  have hRev (i : T) : LeftInverse (q i) (e i) := by
    let : Nonempty (i.val.domain p) := i.property.2
    exact (he i).leftInverse_invFun
  have hChart (i : T) {x : SliceQuotient p} (hx : x ∈ range (e i)) : e i (q i x) = x := by
    obtain ⟨z,rfl⟩ := hx
    rw [hRev i z]
  let I (n : ℕ) := Ioo (-(n+1 : ℝ)) (n+1 : ℝ)
  have hI0 : I 0 = Ioo (-1 : ℝ) 1 := by simp [I]
  have hI (n : ℕ) : MeasurableSet (I n) := isOpen_Ioo.measurableSet
  have hInc : Monotone I := by
    intro n m hnm
    have H : (n : ℝ)+1 ≤ (m : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact Ioo_subset_Ioo (neg_le_neg H) H
  have hCover : (⋃ n, I n) = univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  let U (n : ℕ) (i : T) := range (e i) ∩ (q i) ⁻¹'
    {z : i.val.domain p | windowFits p i.val z (n+1 : ℝ)}
  have hU (n : ℕ) (i : T) : MeasurableSet (U n i) :=
    (he i).measurableSet_range.inter ((hq i) (isClosed_windowFits p i.val (n+1)).measurableSet)
  let η (i : T) (x : SliceQuotient p) := localHorocycleLaw p ν i.val (q i x)
  have hη (i : T) {S : Set ℝ} (hS : MeasurableSet S) : Measurable (fun x => η i x S) :=
    (measurable_centeredHorizontalLeafMeasure_apply _ hS).comp (measurable_subtype_coe.comp (hq i))
  have hηSections (i : T) {S : Set (SliceQuotient p × ℝ)} (hS : MeasurableSet S) :
      Measurable (fun x => η i x (Prod.mk x ⁻¹' S)) :=
    measurable_centeredHorizontalLeafMeasure_apply_sections _ (Subtype.val ∘ q i)
      (measurable_subtype_coe.comp (hq i)) hS
  let F (n : ℕ) (i : T) (x : SliceQuotient p) := (η i x (I 0))⁻¹ * η i x ((Prod.mk x ⁻¹' D) ∩ I n)
  have hInv : Measurable (fun v : ℝ≥0∞ => v⁻¹) := OrderIso.invENNReal.continuous.measurable
  have hF (n : ℕ) (i : T) : Measurable (F n i) :=
    (hInv.comp (hη i (hI 0))).mul <| hηSections i (hD.inter (measurable_snd (hI n)))
  have hPart (n : ℕ) : AEMeasurable (fun x => law x ((Prod.mk x ⁻¹' D) ∩ I n)) ν := by
    let g (x : SliceQuotient p) := ⨆ i : T, (U n i).indicator (F n i) x
    have hg : Measurable g := Measurable.iSup fun i => (hF n i).indicator (hU n i)
    refine ⟨g,hg,?_⟩
    filter_upwards [hGood] with x hx
    have hPoint (i : T) (hi : x ∈ U n i) : law x ((Prod.mk x ⁻¹' D) ∩ I n) = F n i x := by
      have h := hx.2.2.2.2 n i.val i.property.1 (q i x) (hChart i hi.1) hi.2
      let D' := Prod.mk x ⁻¹' D
      have hD' : MeasurableSet D' := measurable_prodMk_left hD
      have hEval := congrArg (fun m : Measure ℝ => m D') h
      change ((law x).restrict (I n)) D' = ((η i x (Ioo (-1 : ℝ) 1))⁻¹ • (η i x).restrict (I n)) D' at hEval
      rw [Measure.restrict_apply hD',Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hD',← hI0] at hEval
      exact hEval
    obtain ⟨B,hB,z,hEq,hFit⟩ := hx.1 n
    let i : T := ⟨B,hB,⟨z⟩⟩
    have heq : q i x = z := by
      change e i z = x at hEq
      rw [← hEq,hRev i z]
    have hi : x ∈ U n i := ⟨⟨z,hEq⟩,by simpa only [mem_preimage,mem_ofPred_eq,heq] using hFit⟩
    change law x ((Prod.mk x ⁻¹' D) ∩ I n) = g x
    refine le_antisymm ?_ (iSup_le fun j => ?_)
    · rw [hPoint i hi]
      exact le_iSup_of_le i (by rw [indicator_of_mem hi])
    · by_cases hj : x ∈ U n j
      · rw [indicator_of_mem hj,← hPoint j hj]
      · rw [indicator_of_notMem hj]
        exact bot_le
  have hEval (x : SliceQuotient p) : law x (Prod.mk x ⁻¹' D) = ⨆ n, law x ((Prod.mk x ⁻¹' D) ∩ I n) := by
    let D' := Prod.mk x ⁻¹' D
    have hUni : (⋃ n, D' ∩ I n) = D' := by rw [← inter_iUnion,hCover,inter_univ]
    calc
      law x D' = law x (⋃ n, D' ∩ I n) := congrArg (law x) hUni.symm
      _ = _ := Monotone.measure_iUnion (μ := law x)
        (show Monotone (fun n => D' ∩ I n) from fun _ _ hnm => inter_subset_inter_right D' (hInc hnm))
  simpa only [hEval] using AEMeasurable.iSup hPart

/-- Ordinary Borel evaluations of the globally glued measures are
measurable up to a null set. -/
theorem aemeasurable_atlasHorocycleLaw_apply (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable) (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    {D : Set ℝ} (hD : MeasurableSet D) : AEMeasurable (fun x => law x D) ν :=
  aemeasurable_atlasHorocycleLaw_apply_sections p ν A hA law hGood (measurable_snd hD)

end Bugeaud

end

/- BugeaudGlobalHorocycleCovariance -/
section

/- Projective covariance of the actual globally glued horocycle measures. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- A set of flow boxes closed under an invariant normalizer gives global
leaf measures that transform projectively by its longitudinal dilation. -/
theorem ae_atlasHorocycleLaw_normalizer_covariance (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable) (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p]))
    (hν : MeasurePreserving (fun x : SliceQuotient p => ((diag2 a ha,b) : Ambient p) • x) ν ν)
    (hClosed : MapsTo (fun B => B.normalizerTranslate p a ha b) A A) :
    ∀ᵐ x ∂ν, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (((diag2 a ha,b) : Ambient p) • x) = d • (law x).map (fun r : ℝ => a^2*r) := by
  let T := A
  let : Countable T := hA.to_subtype
  have hLocal := ae_all_iff.2 (fun i : T => ae_normalizerTranslate_localHorocycleLaw p ν i.val a ha b hν)
  let σ (x : SliceQuotient p) := ((diag2 a ha,b) : Ambient p) • x
  let L : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  let e := L.toMeasurableEquiv
  have hsq : 0 < a^2 := sq_pos_of_ne_zero ha
  let I (n : ℕ) := Ioo (-(n+1 : ℝ)) (n+1 : ℝ)
  have hI0 : I 0 = Ioo (-1 : ℝ) 1 := by simp [I]
  have hInc : Monotone I := by
    intro n m hnm
    have H : (n : ℝ)+1 ≤ (m : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact Ioo_subset_Ioo (neg_le_neg H) H
  have hCover : (⋃ n, I n) = univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  filter_upwards [hGood,hν.quasiMeasurePreserving.tendsto_ae.eventually hGood,hLocal]
    with x hx hx' hLocalx
  let μ := law x
  let μ' := law (σ x)
  let η := μ.map e
  let d := (η (I 0))⁻¹
  let : IsFiniteMeasureOnCompacts μ := hx.2.1
  have hμPos (V : Set ℝ) (hV : V ∈ 𝓝 (0 : ℝ)) : 0 < μ V :=
    (mem_support_iff_forall 0).mp hx.2.2.2.1 V hV
  have hηPos : 0 < η (I 0) := by
    rw [show η (I 0) = μ (e ⁻¹' I 0) from e.measurableEmbedding.map_apply _ _]
    have hV : IsOpen (e ⁻¹' I 0) := isOpen_Ioo.preimage L.continuous
    have h0 : (0 : ℝ) ∈ e ⁻¹' I 0 := by
      change a^2*0 ∈ I 0
      rw [mul_zero,hI0]
      exact ⟨by norm_num,by norm_num⟩
    exact hμPos _ (hV.mem_nhds h0)
  have hηFin : η (I 0) ≠ ∞ := by
    rw [show η (I 0) = μ (e ⁻¹' I 0) from e.measurableEmbedding.map_apply _ _]
    have hs : e ⁻¹' I 0 ⊆ L.symm '' Icc (-1 : ℝ) 1 := by
      intro y hy
      refine ⟨L y,?_,L.symm_apply_apply y⟩
      exact Ioo_subset_Icc_self (hI0 ▸ hy)
    exact (lt_of_le_of_lt (measure_mono hs) ((isCompact_Icc.image L.symm.continuous).measure_lt_top)).ne
  refine ⟨d,ENNReal.inv_pos.mpr hηFin,ENNReal.inv_ne_top.mpr hηPos.ne',?_⟩
  have hAll (n : ℕ) : μ'.restrict (I n) = (d • η).restrict (I n) := by
    obtain ⟨m,hm⟩ := exists_nat_gt ((n+1 : ℝ)/a^2)
    have hSize : (n+1 : ℝ) ≤ a^2*(m+1 : ℝ) := by
      have H := (div_le_iff₀ hsq).mp (hm.le.trans (show (m : ℝ) ≤ (m : ℝ)+1 by linarith))
      simpa only [mul_comm] using H
    obtain ⟨B,hB,q,hq,hFit⟩ := hx.1 m
    let B' := B.normalizerTranslate p a ha b
    let q' := B.normalizerTranslateCoord p a ha b q
    have hB' : B' ∈ A := hClosed hB
    have hq' : B'.chart p q' = σ x := by
      change B'.chart p q' = ((diag2 a ha,b) : Ambient p) • x
      rw [B.normalizerTranslateCoord_chart p a ha b q,hq]
    have hFit' : windowFits p B' q' (n+1 : ℝ) :=
      (Ioo_subset_Ioo (by linarith) (by linarith)).trans
        (B.normalizerTranslateCoord_window p a ha b q hFit)
    let L₁ := localHorocycleLaw p ν B q
    let L₂ := localHorocycleLaw p ν B' q'
    have hLoc : L₂ = L₁.map e := hLocalx ⟨B,hB⟩ q hq
    have hBase := hx.2.2.2.2 m B hB q hq hFit
    have hNext := hx'.2.2.2.2 n B' hB' q' hq' hFit'
    have hDom : e ⁻¹' I n ⊆ I m := by
      intro s hs
      change a^2*s ∈ I n at hs
      constructor
      · apply lt_of_mul_lt_mul_left _ hsq.le
        calc
          a^2*(-(m+1 : ℝ)) = -(a^2*(m+1 : ℝ)) := mul_neg _ _
          _ ≤ -(n+1 : ℝ) := neg_le_neg hSize
          _ < a^2*s := hs.1
      · apply lt_of_mul_lt_mul_left _ hsq.le
        exact hs.2.trans_le hSize
    have hFormula (k : ℕ) (hkn : k ≤ n) :
        η.restrict (I k) = (L₁ (I 0))⁻¹ • L₂.restrict (I k) := by
      have hs : e ⁻¹' I k ⊆ I m := (preimage_mono (hInc hkn)).trans hDom
      have he := congrArg (fun m : Measure ℝ => m.restrict (e ⁻¹' I k)) hBase
      change ((μ.restrict (I m)).restrict (e ⁻¹' I k)) =
        (((L₁ (Ioo (-1 : ℝ) 1))⁻¹ • L₁.restrict (I m)).restrict (e ⁻¹' I k)) at he
      rw [← hI0,Measure.restrict_restrict_of_subset hs,Measure.restrict_smul,
        Measure.restrict_restrict_of_subset hs] at he
      change (μ.map e).restrict (I k) = (L₁ (I 0))⁻¹ • L₂.restrict (I k)
      rw [hLoc,e.restrict_map,e.restrict_map,he,Measure.map_smul]
    have hMass := congrArg (fun m : Measure ℝ => m univ) (hFormula 0 (Nat.zero_le n))
    change η.restrict (I 0) univ = ((L₁ (I 0))⁻¹ • L₂.restrict (I 0)) univ at hMass
    rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at hMass
    have hL₂pos : L₂ (I 0) ≠ 0 := by
      intro hz
      exact hηPos.ne' (by simp [hMass,hz])
    have hCoef : d*(L₁ (I 0))⁻¹ = (L₂ (I 0))⁻¹ := by
      change (η (I 0))⁻¹ * (L₁ (I 0))⁻¹ = _
      apply (ENNReal.mul_left_inj hL₂pos (measure_ne_top L₂ _)).mp
      rw [mul_assoc,← hMass,ENNReal.inv_mul_cancel hηPos.ne' hηFin,
        ENNReal.inv_mul_cancel hL₂pos (measure_ne_top L₂ _)]
    change μ'.restrict (I n) = (d • η).restrict (I n)
    change μ'.restrict (I n) = (L₂ (Ioo (-1 : ℝ) 1))⁻¹ • L₂.restrict (I n) at hNext
    rw [← hI0] at hNext
    rw [hNext,Measure.restrict_smul,hFormula n le_rfl,smul_smul,hCoef]
  have hEq := Measure.restrict_iUnion_congr.2 hAll
  rwa [hCover,Measure.restrict_univ,Measure.restrict_univ] at hEq

private def chartSaturation {Q J : Type*} (f : J → Q → Q) (S : Set Q) : ℕ → Set Q
  | 0 => S
  | n+1 => chartSaturation f S n ∪ ⋃ j, f j '' chartSaturation f S n

private theorem exists_countable_closed_atlas {Q J : Type*} [Countable J]
    (f : J → Q → Q) {S : Set Q} (hS : S.Countable) :
    ∃ T : Set Q, T.Countable ∧ S ⊆ T ∧ ∀ j, MapsTo (f j) T T := by
  let A := chartSaturation f S
  have hA (n : ℕ) : (A n).Countable := by
    induction n with
    | zero => exact hS
    | succ n ih => exact ih.union (Set.countable_iUnion fun j => ih.image (f j))
  refine ⟨⋃ n, A n,Set.countable_iUnion hA,subset_iUnion A 0,?_⟩
  intro j x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  change f j x ∈ A n ∪ ⋃ k, f k '' A n
  exact Or.inr (mem_iUnion.mpr ⟨j,⟨x,hn,rfl⟩⟩)

/-- One countable atlas and one normalized global leaf family may be chosen
simultaneously for any countable family of preserving normalizers and
can include any prescribed countable set of boxes. -/
theorem exists_horocycleLaw_family_for_normalizers_including
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    {A₀ : Set (ArithmeticHorocycleFlowbox p)} (hA₀ : A₀.Countable)
    {J : Type*} [Countable J] (a : J → {r : ℝ // r ≠ 0}) (b : J → SL(2,ℚ_[p]))
    (hν : ∀ j, MeasurePreserving (fun x : SliceQuotient p =>
      ((diag2 (a j).val (a j).property,b j) : Ambient p) • x) (ν : Measure _) ν) :
    ∃ (A : Set (ArithmeticHorocycleFlowbox p)) (law : SliceQuotient p → Measure ℝ), A.Countable ∧ A₀ ⊆ A ∧
      (∀ᵐ x ∂(ν : Measure _), HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p (ν : Measure _) A x (law x)) ∧
      (∀ᵐ x ∂(ν : Measure _), ∀ j, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
        law (((diag2 (a j).val (a j).property,b j) : Ambient p) • x) =
          d • (law x).map (fun r : ℝ => (a j).val^2*r)) := by
  classical
  let μ : Measure (SliceQuotient p) := ν
  obtain ⟨S,hS,hWin⟩ := exists_countable_horocycle_atlas p ν hCone hK hνK
  let f (j : J) (B : ArithmeticHorocycleFlowbox p) := B.normalizerTranslate p (a j).val (a j).property (b j)
  obtain ⟨A,hA,hSub,hClose⟩ := exists_countable_closed_atlas f (hS.union hA₀)
  have hW : ∀ᵐ x ∂μ, HasHorocycleWindowsOn p A x := by
    filter_upwards [hWin] with x hx n
    obtain ⟨B,hB,q,hq,hFit⟩ := hx n
    exact ⟨B,hSub (Or.inl hB),q,hq,hFit⟩
  let law (x : SliceQuotient p) : Measure ℝ :=
    if h : ∃ η : Measure ℝ, IsAtlasHorocycleLaw p μ A x η then Classical.choose h else 0
  have hL : ∀ᵐ x ∂μ, IsAtlasHorocycleLaw p μ A x (law x) := by
    filter_upwards [ae_exists_locallyFinite_horocycleLaw_on_atlas p μ A hA hW] with x hx
    simpa only [law,dif_pos hx] using Classical.choose_spec hx
  have hGood := hW.and hL
  refine ⟨A,law,hA,fun _ h => hSub (Or.inr h),hGood,ae_all_iff.2 fun j => ?_⟩
  exact ae_atlasHorocycleLaw_normalizer_covariance p μ A hA law hGood (a j).val (a j).property (b j)
    (hν j) (hClose j)


end Bugeaud

end

/- BugeaudConeHorocycleFamily -/
section

/- One measurable-evaluation horocycle family for the real and p-adic
diagonal powers of the compact arithmetic cone argument. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

variable (p : ℕ) [Fact p.Prime]

private theorem diag2_real_one : diag2 (1 : ℝ) one_ne_zero = 1 := by
  apply Subtype.ext
  rw [diag2_coe',coe_one,inv_one,Matrix.one_fin_two]

private theorem padicDiagonal_action_iterate (n : ℕ) (x : SliceQuotient p) :
    (fun y : SliceQuotient p => ((1,padicDiagonal p) : Ambient p) • y)^[n] x =
      ((1,padicDiagonal p ^ n) : Ambient p) • x := by
  induction n with
  | zero =>
    rw [Function.iterate_zero,id_eq,pow_zero]
    have hOne : ((1,1) : Ambient p) = (1 : Ambient p) := rfl
    rw [hOne,one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,← mul_smul]
    congr 1
    exact Prod.ext (mul_one _) (pow_succ' _ _).symm

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- The selected global family includes the given cover boxes, is
projectively covariant for the real diagonal powers, and is exactly
invariant along the pure p-adic diagonal powers. -/
theorem exists_horocycleLaw_family_for_cone_powers
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    {A₀ : Set (ArithmeticHorocycleFlowbox p)} (hA₀ : A₀.Countable) :
    ∃ (A : Set (ArithmeticHorocycleFlowbox p)) (law : SliceQuotient p → Measure ℝ), A.Countable ∧ A₀ ⊆ A ∧
      (∀ᵐ x ∂(ν : Measure _), HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p (ν : Measure _) A x (law x)) ∧
      (∀ᵐ x ∂(ν : Measure _),
        (∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ law (realTime p n • x) =
          d • (law x).map (fun r : ℝ => ((Real.exp n)⁻¹)^2*r)) ∧
        ∀ n : ℕ, law (((1,padicDiagonal p^n) : Ambient p) • x) = law x) := by
  let μ : Measure (SliceQuotient p) := ν
  let a : (ℕ ⊕ ℕ) → {r : ℝ // r ≠ 0} := Sum.elim
    (fun n => ⟨(Real.exp n)⁻¹,inv_ne_zero (Real.exp_ne_zero _)⟩) (fun _ => ⟨1,one_ne_zero⟩)
  let b : (ℕ ⊕ ℕ) → SL(2,ℚ_[p]) := Sum.elim (fun _ => 1) (fun n => padicDiagonal p^n)
  have hPadic := measurePreserving_padicDiagonal_of_cone_invariant p μ hCone
  have hPres (j : ℕ ⊕ ℕ) : MeasurePreserving (fun x : SliceQuotient p =>
      ((diag2 (a j).val (a j).property,b j) : Ambient p) • x) μ μ := by
    rcases j with n | n
    · exact realDiagonalInvariant_of_coneInvariant p ν hCone ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
    · have hIter := hPadic.iterate n
      have he : (fun y : SliceQuotient p => ((1,padicDiagonal p) : Ambient p) • y)^[n] =
          fun x : SliceQuotient p => ((1,padicDiagonal p ^ n) : Ambient p) • x :=
        funext (padicDiagonal_action_iterate p n)
      rw [he] at hIter
      change MeasurePreserving (fun x : SliceQuotient p =>
        ((diag2 (1 : ℝ) one_ne_zero,padicDiagonal p^n) : Ambient p) • x) μ μ
      rwa [diag2_real_one]
  obtain ⟨A,law,hA,hSub,hGood,hAll⟩ :=
    exists_horocycleLaw_family_for_normalizers_including p ν hCone hK hνK hA₀ a b hPres
  have hAt (n : ℕ) := (hPres (.inr n)).quasiMeasurePreserving.tendsto_ae.eventually hGood
  have hAt' : ∀ᵐ x ∂μ, ∀ n : ℕ, IsAtlasHorocycleLaw p μ A (((1,padicDiagonal p^n) : Ambient p) • x)
      (law (((1,padicDiagonal p^n) : Ambient p) • x)) := by
    apply ae_all_iff.2
    intro n
    have H := (hAt n).mono fun _ h => h.2
    simpa only [a,b,Sum.elim_inr,diag2_real_one] using H
  refine ⟨A,law,hA,hSub,hGood,?_⟩
  filter_upwards [hAll,hGood,hAt'] with x hx hX hShift
  constructor
  · intro n
    exact hx (.inl n)
  · intro n
    obtain ⟨d,hd,hdf,he⟩ := hx (.inr n)
    simp only [a,b,Sum.elim_inr,diag2_real_one,one_pow,one_mul] at he
    change law (((1,padicDiagonal p^n) : Ambient p) • x) = d • (law x).map id at he
    rw [Measure.map_id] at he
    have hMass := congrArg (fun m : Measure ℝ => m (Ioo (-1 : ℝ) 1)) he
    change law (((1,padicDiagonal p^n) : Ambient p) • x) (Ioo (-1 : ℝ) 1) =
      (d • law x) (Ioo (-1 : ℝ) 1) at hMass
    rw [(hShift n).2.1,Measure.smul_apply,smul_eq_mul,hX.2.2.1,mul_one] at hMass
    rwa [← hMass,one_smul] at he

end Bugeaud

end

/- BugeaudHorocycleAtomlessness -/
section

/- Infinitely massive horocycle measures have no atom at their origin. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

private theorem preimage_scaled_openWindow {R : ℝ} (hR : 0 < R) :
    (fun t : ℝ => R⁻¹*t) ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-R) R := by
  ext t
  change (-1 < R⁻¹*t ∧ R⁻¹*t < 1) ↔ -R < t ∧ t < R
  rw [← div_eq_inv_mul,lt_div_iff₀ hR,div_lt_iff₀ hR,neg_one_mul,one_mul]

private theorem preimage_scaled_origin {R : ℝ} (hR : 0 < R) :
    (fun t : ℝ => R⁻¹*t) ⁻¹' ({0} : Set ℝ) = {0} := by
  ext t
  change R⁻¹*t = 0 ↔ t = 0
  rw [mul_eq_zero,or_iff_right (inv_ne_zero hR.ne')]

/-- In a stationary family of normalized, projectively covariant measures
on the line, a nonzero atom at the origin forces total mass one. The
normalizing windows pulled back along the contracting maps exhaust the line. -/
theorem ae_total_mass_one_of_origin_atom
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (law : X → Measure ℝ) (F : ℕ → X → X) (hF : ∀ n, MeasurePreserving (F n) ν ν)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (hRmono : Monotone R)
    (hCover : (⋃ n, Ioo (-(R n)) (R n)) = univ)
    (hNorm : ∀ᵐ x ∂ν, law x (Ioo (-1 : ℝ) 1) = 1)
    (hCov : ∀ᵐ x ∂ν, ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (F n x) = d • (law x).map (fun r : ℝ => (R n)⁻¹*r))
    (hAtom : AEMeasurable (fun x => law x {0}) ν) :
    ∀ᵐ x ∂ν, law x {0} ≠ 0 → law x univ = 1 := by
  let W := Ioo (-1 : ℝ) 1
  let I (n : ℕ) := Ioo (-(R n)) (R n)
  let a (x : X) := law x ({0} : Set ℝ)
  let S (n : ℕ) (r : ℝ) := (R n)⁻¹*r
  have hSm (n : ℕ) : Measurable (S n) := measurable_const.mul measurable_id
  have hRp (n : ℕ) : 0 < R n := zero_lt_one.trans_le (hR n)
  have hWin (n : ℕ) : W ⊆ I n := Ioo_subset_Ioo (neg_le_neg (hR n)) (hR n)
  have hAtomWin : ({0} : Set ℝ) ⊆ W := singleton_subset_iff.mpr ⟨neg_one_lt_zero,zero_lt_one⟩
  have hBound : ∀ᵐ x ∂ν, a x ≤ 1 :=
    hNorm.mono fun x hx => (measure_mono hAtomWin).trans_eq hx
  have hNormAll : ∀ᵐ x ∂ν, ∀ n, law (F n x) W = 1 := ae_all_iff.2
    fun n => (hF n).quasiMeasurePreserving.tendsto_ae.eventually hNorm
  have hMass (x : X) (n : ℕ) (d : ℝ≥0∞)
      (hd : law (F n x) = d • (law x).map (S n)) :
      law (F n x) W = d * law x (I n) ∧ a (F n x) = d * a x := by
    constructor
    · rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hSm n) measurableSet_Ioo,
        preimage_scaled_openWindow (hRp n)]
    · change law (F n x) ({0} : Set ℝ) = d * law x {0}
      rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hSm n) (measurableSet_singleton 0),
        preimage_scaled_origin (hRp n)]
  have hLe (n : ℕ) : a ∘ F n ≤ᵐ[ν] a := by
    filter_upwards [hCov,hNorm,hNormAll] with x hx hA hB
    obtain ⟨d,_,_,hd⟩ := hx n
    obtain ⟨hW,hAtomEq⟩ := hMass x n d hd
    have hWinOne : 1 ≤ law x (I n) := hA.symm.trans_le (measure_mono (hWin n))
    have hOne : d ≤ 1 := calc
      d = d * 1 := (mul_one d).symm
      _ ≤ d * law x (I n) := by gcongr
      _ = 1 := hW.symm.trans (hB n)
    change a (F n x) ≤ a x
    rw [hAtomEq]
    exact mul_le_of_le_one_left' hOne
  have hStable (n : ℕ) : a ∘ F n =ᵐ[ν] a := by
    have hComp : lintegral ν (a ∘ F n) = ∫⁻ x, a x ∂ν := by
      have hA : AEMeasurable a (ν.map (F n)) := (hF n).map_eq.symm ▸ hAtom
      simpa only [(hF n).map_eq] using lintegral_comp' hA (hF n).measurable.aemeasurable
    apply ae_eq_of_ae_le_of_lintegral_le (hLe n) _ hAtom hComp.symm.le
    rw [hComp]
    exact ((lintegral_mono_ae hBound).trans_lt (lintegral_const_lt_top ENNReal.one_ne_top)).ne
  have hStableAll : ∀ᵐ x ∂ν, ∀ n, a (F n x) = a x := ae_all_iff.2 hStable
  filter_upwards [hCov,hNormAll,hStableAll,hBound] with x hx hB hEq hBoundx
  intro ha
  have hAi : a x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hBoundx
  have hOne (n : ℕ) : law x (I n) = 1 := by
    obtain ⟨d,_,_,hd⟩ := hx n
    obtain ⟨hW,hAtomEq⟩ := hMass x n d hd
    have hSame : d * a x = 1 * a x := by rw [← hAtomEq,hEq n,one_mul]
    have hD : d = 1 := (ENNReal.mul_left_inj ha hAi).mp hSame
    rwa [hD,one_mul,hB n,eq_comm] at hW
  have hMono : Monotone I := fun m n hmn =>
    Ioo_subset_Ioo (neg_le_neg (hRmono hmn)) (hRmono hmn)
  rw [← hCover,hMono.measure_iUnion]
  simp only [hOne,iSup_const]

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- Infinite laws for the compact arithmetic cone action are atomless at the basepoint. -/
theorem ae_horocycleLaw_no_origin_atom_of_infinite
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (law x))
    (hCov : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (realTime p n • x) = d • (law x).map (fun r : ℝ => ((Real.exp n)⁻¹)^2*r)) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), law x univ = ∞ → law x {0} = 0 := by
  let μ : Measure (SliceQuotient p) := ν
  let F (n : ℕ) (x : SliceQuotient p) := realTime p n • x
  let R (n : ℕ) := (Real.exp n)^2
  have hR (n : ℕ) : 1 ≤ R n := by
    have hExp : 1 ≤ Real.exp (n : ℝ) := (Real.one_le_exp_iff).mpr (Nat.cast_nonneg n)
    calc
      1 ≤ Real.exp (n : ℝ) := hExp
      _ ≤ R n := le_self_pow₀ hExp (by decide)
  have hRmono : Monotone R := by
    intro m n hmn
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (Nat.cast_le.mpr hmn)) _
  have hCover : (⋃ n, Ioo (-(R n)) (R n)) = univ := by
    rw [iUnion_eq_univ_iff]
    intro t
    obtain ⟨n,hn⟩ := exists_nat_ge |t|
    have hExp : 1 ≤ Real.exp (n : ℝ) := (Real.one_le_exp_iff).mpr (Nat.cast_nonneg n)
    have ht : |t| < R n := calc
      |t| ≤ (n : ℝ) := hn
      _ < (n : ℝ) + 1 := lt_add_one _
      _ ≤ Real.exp (n : ℝ) := Real.add_one_le_exp _
      _ ≤ R n := le_self_pow₀ hExp (by decide)
    exact ⟨n,lt_of_lt_of_le (neg_lt_neg ht) (neg_abs_le t),(le_abs_self t).trans_lt ht⟩
  have hF (n : ℕ) : MeasurePreserving (F n) μ μ :=
    realDiagonalInvariant_of_coneInvariant p ν hCone
      ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
  have hNorm : ∀ᵐ x ∂μ, law x (Ioo (-1 : ℝ) 1) = 1 :=
    hGood.mono fun _ hx => hx.2.2.1
  have hAtom : AEMeasurable (fun x => law x {0}) μ :=
    aemeasurable_atlasHorocycleLaw_apply p μ A hA law hGood
    (measurableSet_singleton (0 : ℝ))
  have hCov' : ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (F n x) = d • (law x).map (fun r : ℝ => (R n)⁻¹*r) := by
    simpa only [F,R,← inv_pow] using hCov
  have H := ae_total_mass_one_of_origin_atom μ law F hF R hR hRmono hCover hNorm hCov' hAtom
  refine H.mono (fun x hx hinf => by_contra fun ha => ?_)
  exact ENNReal.top_ne_one (hinf.symm.trans (hx ha))

end Bugeaud

end

/- BugeaudHorocycleSmallBalls -/
section

/- A uniform small inner ball for the doubling inequality on a set
of almost full measure, as in Lindenstrauss's Corollary 7.7. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- A fixed sequence of positive closed-ball radii decreasing to zero. -/
noncomputable def shrinkingHorocycleRadius (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

theorem shrinkingHorocycleRadius_pos (n : ℕ) : 0 < shrinkingHorocycleRadius n := by
  have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact inv_pos.mpr (by positivity)

private theorem smallRadius_lt_one (n : ℕ) : shrinkingHorocycleRadius n < 1 := by
  have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact inv_lt_one_of_one_lt₀ (by linarith)

private theorem smallRadius_antitone : Antitone shrinkingHorocycleRadius := by
  intro i j hij
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj : 0 ≤ (j : ℝ) := hi.trans hij'
  exact (inv_le_inv₀ (by positivity : 0 < (j : ℝ)+2) (by positivity : 0 < (i : ℝ)+2)).mpr
    (by linarith)

noncomputable def shrinkingHorocycleWindow (n : ℕ) : Set ℝ :=
  Icc (-shrinkingHorocycleRadius n) (shrinkingHorocycleRadius n)

theorem shrinkingHorocycleWindow_antitone : Antitone shrinkingHorocycleWindow :=
  fun _ _ h => Icc_subset_Icc (neg_le_neg (smallRadius_antitone h)) (smallRadius_antitone h)

theorem iInter_shrinkingHorocycleWindow : (⋂ n, shrinkingHorocycleWindow n) = ({0} : Set ℝ) := by
  ext t
  constructor
  · intro ht
    change t = 0
    by_contra ht₀
    obtain ⟨n,hn,hr⟩ := Real.exists_nat_pos_inv_lt (abs_pos.mpr ht₀)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : shrinkingHorocycleRadius n < |t| :=
      ((inv_le_inv₀ (by positivity : 0 < (n : ℝ)+2) hn').mpr
        (by linarith : (n : ℝ) ≤ (n : ℝ)+2)).trans_lt hr
    have hIn := mem_iInter.mp ht n
    exact (not_le_of_gt hlt) (abs_le.mpr hIn)
  · rintro rfl
    exact mem_iInter.mpr fun n => ⟨neg_nonpos.mpr (shrinkingHorocycleRadius_pos n).le,
      (shrinkingHorocycleRadius_pos n).le⟩

/-- Every fixed positive mass threshold bounds the mass of one uniform
inner ball outside a set of arbitrarily small measure. -/
theorem exists_uniform_small_horocycle_ball
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (law : X → Measure ℝ)
    (hEval : ∀ s : Set ℝ, MeasurableSet s → AEMeasurable (fun x => law x s) ν)
    (hLoc : ∀ᵐ x ∂ν, IsFiniteMeasureOnCompacts (law x) ∧ law x ({0} : Set ℝ) = 0)
    {b ε : ℝ≥0∞} (hb : 0 < b) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ν {x | b ≤ law x (Icc (-r) r)} < ε := by
  let B (n : ℕ) := {x | b ≤ law x (shrinkingHorocycleWindow n)}
  have hB (n : ℕ) : NullMeasurableSet (B n) ν :=
    (hEval _ measurableSet_Icc).nullMeasurableSet_preimage measurableSet_Ici
  have hAnti : Antitone B := fun i j hij _ h =>
    h.trans (measure_mono (shrinkingHorocycleWindow_antitone hij))
  have hZero : ν (⋂ n, B n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hLoc] with x hx
    have hFin : IsFiniteMeasureOnCompacts (law x) := hx.1
    have hLeaf := (shrinkingHorocycleWindow_antitone.measure_iInter
      (μ := law x) (fun _ => measurableSet_Icc.nullMeasurableSet)
      ⟨0,isCompact_Icc.measure_lt_top.ne⟩)
    rw [iInter_shrinkingHorocycleWindow,hx.2] at hLeaf
    intro hAll
    have hEvery : ∀ n : ℕ, x ∈ B n := mem_iInter.mp hAll
    have hLower : b ≤ ⨅ n, law x (shrinkingHorocycleWindow n) := le_iInf fun n => hEvery n
    exact (not_le_of_gt hb) (hLeaf ▸ hLower)
  rw [hAnti.measure_iInter hB ⟨0,measure_ne_top ν _⟩] at hZero
  have hSome : ∃ n, ν (B n) < ε := by
    by_contra! hContra
    have hLower : ε ≤ ⨅ n, ν (B n) := le_iInf hContra
    exact (not_le_of_gt hε) (hZero ▸ hLower)
  obtain ⟨n,hn⟩ := hSome
  exact ⟨shrinkingHorocycleRadius n,shrinkingHorocycleRadius_pos n,smallRadius_lt_one n,hn⟩

/-- A normalized leaf measure atomless at zero has the strict doubling
inequality at unit radius on a set of arbitrarily large measure. -/
theorem exists_horocycle_doubling_at_unit_scale
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (law : X → Measure ℝ)
    (hEval : ∀ s : Set ℝ, MeasurableSet s → AEMeasurable (fun x => law x s) ν)
    (hGood : ∀ᵐ x ∂ν, IsFiniteMeasureOnCompacts (law x) ∧
      law x ({0} : Set ℝ) = 0 ∧ law x (Ioo (-1 : ℝ) 1) = 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ν {x | law x (Icc (-1 : ℝ) 1) ≤ 2 * law x (Icc (-r) r)} < ε := by
  obtain ⟨r,hr,hr₁,hSmall⟩ :=
    exists_uniform_small_horocycle_ball ν law hEval (hGood.mono fun _ hx => ⟨hx.1,hx.2.1⟩)
      (ENNReal.half_pos (a := 1) one_ne_zero) hε
  refine ⟨r,hr,hr₁,lt_of_le_of_lt (measure_mono_ae ?_) hSmall⟩
  filter_upwards [hGood] with x hx hx'
  change 1 / 2 ≤ law x (Icc (-r) r)
  have hNorm : 1 ≤ law x (Icc (-1 : ℝ) 1) :=
    hx.2.2.symm.trans_le (measure_mono Ioo_subset_Icc_self)
  have hTwo : (1 : ℝ≥0∞) ≤ 2 * law x (Icc (-r) r) := hNorm.trans hx'
  rw [mul_comm] at hTwo
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).2 hTwo

end Bugeaud

end

/- BugeaudHorocycleTranslationCovariance -/
section

/- Projective invariance of the normalized global leaf law under moving
the distinguished point along its upper horocycle. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

private theorem eq_smul_of_restrict_exhaustion {X : Type*} [MeasurableSpace X]
    (I : ℕ → Set X) (hI : Monotone I) (hCover : (⋃ n, I n) = univ)
    {μ ξ : Measure X} (hNorm : ξ (I 0) = 1)
    (hLocal : ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ ξ.restrict (I n) = d • μ.restrict (I n)) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ ξ = d • μ := by
  have hCoeff (n : ℕ) {d : ℝ≥0∞} (heq : ξ.restrict (I n) = d • μ.restrict (I n)) :
      d = (μ (I 0))⁻¹ := by
    have H := congrArg (fun m : Measure X => m (I 0)) heq
    change (ξ.restrict (I n)) (I 0) = (d • μ.restrict (I n)) (I 0) at H
    rw [Measure.restrict_eq_self _ (hI (Nat.zero_le n)),hNorm,
      Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (hI (Nat.zero_le n))] at H
    exact ENNReal.eq_inv_of_mul_eq_one_left H.symm
  obtain ⟨d,hd,hdf,h0⟩ := hLocal 0
  let r := (μ (I 0))⁻¹
  have hdR : d = r := hCoeff 0 h0
  refine ⟨r,hdR ▸ hd,hdR ▸ hdf,?_⟩
  have hEq : ξ.restrict (⋃ n, I n) = (r • μ).restrict (⋃ n, I n) := by
    apply Measure.restrict_iUnion_congr.2
    intro n
    obtain ⟨c,_,_,hc⟩ := hLocal n
    rw [Measure.restrict_smul]
    change ξ.restrict (I n) = (μ (I 0))⁻¹ • μ.restrict (I n)
    rw [← hCoeff n hc]
    exact hc
  rwa [hCover,Measure.restrict_univ,Measure.restrict_univ] at hEq

private theorem localNormalizer_ne_zero_of_agreement {X : Type*} [MeasurableSpace X]
    {μ η : Measure X} {E I : Set X} (hE : E ⊆ I) (hNorm : μ E = 1)
    (hAgreement : μ.restrict I = (η E)⁻¹ • η.restrict I) : η E ≠ 0 := by
  intro hZero
  have h := congrArg (fun m : Measure X => m E) hAgreement
  change (μ.restrict I) E = ((η E)⁻¹ • η.restrict I) E at h
  rw [Measure.restrict_eq_self _ hE,hNorm,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_eq_self _ hE,hZero,mul_zero] at h
  exact one_ne_zero h

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)]

/-- The normalized measures at two good points of the same horocycle are
projectively related by translation by the negative displacement. -/
theorem atlasHorocycleLaw_upper_translate (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) {x : SliceQuotient p} (s : ℝ)
    (hWin : HasHorocycleWindowsOn p A x) {μ ξ : Measure ℝ}
    (hμ : IsAtlasHorocycleLaw p ν A x μ)
    (hξ : IsAtlasHorocycleLaw p ν A (upperUnipotent p s • x) ξ) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ ξ = d • μ.map (fun t : ℝ => t-s) := by
  let I (n : ℕ) := Ioo (-(n+1 : ℝ)) (n+1 : ℝ)
  let E := Ioo (-1 : ℝ) 1
  have hI0 : I 0 = E := by simp [I,E]
  have hInc : Monotone I := by
    intro n m hnm
    have H : (n : ℝ)+1 ≤ (m : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact Ioo_subset_Ioo (neg_le_neg H) H
  have hCover : (⋃ n, I n) = univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  let e := (Homeomorph.subRight s).toMeasurableEquiv
  have hNorm : ξ (I 0) = 1 := hI0.symm ▸ hξ.2.1
  apply eq_smul_of_restrict_exhaustion I hInc hCover hNorm
  intro n
  obtain ⟨m,hm⟩ := exists_nat_gt ((n+1 : ℝ)+|s|)
  obtain ⟨B,hB,q,hq,hFit⟩ := hWin m
  have hm' : (n+1 : ℝ) ≤ (m+1 : ℝ) := by linarith [abs_nonneg s]
  have hMove : q.val.2+s ∈ B.longitudinal := hFit
    ⟨by linarith [neg_abs_le s],by linarith [le_abs_self s]⟩
  let q' : B.domain p := ⟨(q.val.1,q.val.2+s),q.property.1,hMove⟩
  have hPoint : B.chart p q' = upperUnipotent p s • x := by
    rw [← hq]
    exact (arithmeticHorocycleChart_translate p B.center q.val.1 q.val.2 s).symm
  have hFit' : windowFits p B q' (n+1 : ℝ) := by
    intro t ht
    have hL : q.val.2+s-(n+1 : ℝ) < t := ht.1
    have hR : t < q.val.2+s+(n+1 : ℝ) := ht.2
    exact hFit ⟨by linarith [neg_abs_le s],by linarith [le_abs_self s]⟩
  let L := localHorocycleLaw p ν B q
  let L' := localHorocycleLaw p ν B q'
  have hLocal : L' = L.map e := centeredHorizontalLeafMeasure_translate
    (arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal) q.val.1 q.val.2 s
  have hBase : μ.restrict (I m) = (L E)⁻¹ • L.restrict (I m) := hμ.2.2.2 m B hB q hq hFit
  have hNext : ξ.restrict (I n) = (L' E)⁻¹ • L'.restrict (I n) := hξ.2.2.2 n B hB q' hPoint hFit'
  have hE (k : ℕ) : E ⊆ I k := by rw [← hI0]; exact hInc (Nat.zero_le k)
  have hA := localNormalizer_ne_zero_of_agreement (hE m) hμ.2.1 hBase
  have hA' := localNormalizer_ne_zero_of_agreement (hE n) hξ.2.1 hNext
  have hDom : e ⁻¹' I n ⊆ I m := by
    intro t ht
    change t-s ∈ I n at ht
    exact ⟨by linarith [ht.1,neg_abs_le s],by linarith [ht.2,le_abs_self s]⟩
  have hFormula : (μ.map e).restrict (I n) = (L E)⁻¹ • L'.restrict (I n) := by
    have he := congrArg (fun η : Measure ℝ => η.restrict (e ⁻¹' I n)) hBase
    rw [Measure.restrict_restrict_of_subset hDom,Measure.restrict_smul,
      Measure.restrict_restrict_of_subset hDom] at he
    rw [hLocal,e.restrict_map,e.restrict_map,he,Measure.map_smul]
  let c := (L' E)⁻¹ * L E
  refine ⟨c,ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hA,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hA') (measure_ne_top _ _),?_⟩
  change ξ.restrict (I n) = c • (μ.map e).restrict (I n)
  rw [hNext,hFormula,smul_smul]
  have hc : c*(L E)⁻¹ = (L' E)⁻¹ := by
    change ((L' E)⁻¹ * L E) * (L E)⁻¹ = _
    rw [mul_assoc,ENNReal.mul_inv_cancel hA (measure_ne_top _ _),mul_one]
  rw [hc]

end Bugeaud

end

/- BugeaudFiniteHorocycleDirac -/
section

/- On the finite-mass part, stationarity and contraction force the
normalized horocycle law to be the Dirac measure at zero. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

private theorem preimage_scaled_closedWindow {R : ℝ} (hR : 0 < R) (r : ℝ) :
    (fun s : ℝ => R⁻¹*s) ⁻¹' Icc (-r) r = Icc (-(R*r)) (R*r) := by
  ext t
  change (-r ≤ R⁻¹*t ∧ R⁻¹*t ≤ r) ↔ -(R*r) ≤ t ∧ t ≤ R*r
  rw [← div_eq_inv_mul,le_div_iff₀ hR,div_le_iff₀ hR,neg_mul]
  rw [mul_comm r R]

private theorem ae_closed_ball_mass_eq_total_of_finite
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (law : X → Measure ℝ) (F : ℕ → X → X) (hF : ∀ n, MeasurePreserving (F n) ν ν)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (hRmono : Monotone R)
    (hCover : (⋃ n, Ioo (-(R n)) (R n)) = univ)
    (hNorm : ∀ᵐ x ∂ν, law x (Ioo (-1 : ℝ) 1) = 1)
    (hCov : ∀ᵐ x ∂ν, ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (F n x) = d • (law x).map (fun r : ℝ => (R n)⁻¹*r))
    (hEval : ∀ s : Set ℝ, MeasurableSet s → AEMeasurable (fun x => law x s) ν)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂ν, law x univ ≠ ∞ → law x (Icc (-r) r) = law x univ := by
  let W := Icc (-r) r
  let I (n : ℕ) := Icc (-(R n*r)) (R n*r)
  let a (x : X) := law x W / law x univ
  let S (n : ℕ) (s : ℝ) := (R n)⁻¹*s
  have hSm (n : ℕ) : Measurable (S n) := measurable_const.mul measurable_id
  have hRp (n : ℕ) : 0 < R n := zero_lt_one.trans_le (hR n)
  have hWin (n : ℕ) : W ⊆ I n := by
    have hRr := mul_le_mul_of_nonneg_right (hR n) hr.le
    rw [one_mul] at hRr
    exact Icc_subset_Icc (neg_le_neg hRr) hRr
  have hBound (x : X) : a x ≤ 1 :=
    (ENNReal.div_le_div_right (measure_mono (subset_univ W)) _).trans ENNReal.div_self_le_one
  have hMeas : AEMeasurable a ν := (hEval W measurableSet_Icc).div (hEval _ MeasurableSet.univ)
  have hMass (x : X) (n : ℕ) (d : ℝ≥0∞) (hd₀ : d ≠ 0) (hd₁ : d ≠ ∞)
      (hd : law (F n x) = d • (law x).map (S n)) :
      a (F n x) = law x (I n) / law x univ := by
    have hW : law (F n x) W = d * law x (I n) := by
      rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hSm n) measurableSet_Icc,
        preimage_scaled_closedWindow (hRp n)]
    have hTotal : law (F n x) univ = d * law x univ := by
      rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hSm n) MeasurableSet.univ,preimage_univ]
    change law (F n x) W / law (F n x) univ = _
    rw [hW,hTotal,ENNReal.mul_div_mul_left _ _ hd₀ hd₁]
  have hLe (n : ℕ) : a ≤ᵐ[ν] a ∘ F n := by
    filter_upwards [hCov] with x hx
    obtain ⟨d,hd₀,hd₁,hd⟩ := hx n
    change a x ≤ a (F n x)
    rw [hMass x n d hd₀.ne' hd₁ hd]
    exact ENNReal.div_le_div_right (measure_mono (hWin n)) _
  have hStable (n : ℕ) : a =ᵐ[ν] a ∘ F n := by
    have hComp : lintegral ν (a ∘ F n) = ∫⁻ x, a x ∂ν := by
      have hA : AEMeasurable a (ν.map (F n)) := (hF n).map_eq.symm ▸ hMeas
      simpa only [(hF n).map_eq] using lintegral_comp' hA (hF n).measurable.aemeasurable
    apply ae_eq_of_ae_le_of_lintegral_le (hLe n) _
      (hMeas.comp_quasiMeasurePreserving (hF n).quasiMeasurePreserving) hComp.le
    exact ((lintegral_mono hBound).trans_lt (lintegral_const_lt_top ENNReal.one_ne_top)).ne
  have hStableAll : ∀ᵐ x ∂ν, ∀ n, a x = a (F n x) := ae_all_iff.2 hStable
  filter_upwards [hCov,hNorm,hStableAll] with x hx hX hEqual
  intro hFin
  have hPos : law x univ ≠ 0 := by
    have H : 1 ≤ law x univ := hX.symm.trans_le (measure_mono (subset_univ _))
    exact (zero_lt_one.trans_le H).ne'
  have hEach (n : ℕ) : law x (I n) = law x W := by
    obtain ⟨d,hd₀,hd₁,hd⟩ := hx n
    have h := (hMass x n d hd₀.ne' hd₁ hd).symm.trans (hEqual n).symm
    exact (ENNReal.mul_left_inj (ENNReal.inv_ne_zero.mpr hFin) (ENNReal.inv_ne_top.mpr hPos)).mp h
  have hMono : Monotone I := fun m n hmn =>
    Icc_subset_Icc (neg_le_neg (mul_le_mul_of_nonneg_right (hRmono hmn) hr.le))
      (mul_le_mul_of_nonneg_right (hRmono hmn) hr.le)
  have hUni : (⋃ n, I n) = univ := by
    rw [iUnion_eq_univ_iff]
    intro t
    obtain ⟨n,hn⟩ := iUnion_eq_univ_iff.mp hCover (t / r)
    have hL : -(R n) < t / r := hn.1
    have hU : t / r < R n := hn.2
    refine ⟨n,?_,((div_lt_iff₀ hr).mp hU).le⟩
    simpa only [neg_mul] using ((lt_div_iff₀ hr).mp hL).le
  change law x W = law x univ
  rw [← hUni,hMono.measure_iUnion]
  simp only [hEach,iSup_const]

/-- Every finite-mass normalized law is the unit atom at its basepoint in
a stationary family with arbitrarily strong contracting dilations. -/
theorem ae_finite_law_eq_dirac_of_contracting_covariance
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (law : X → Measure ℝ) (F : ℕ → X → X) (hF : ∀ n, MeasurePreserving (F n) ν ν)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (hRmono : Monotone R)
    (hCover : (⋃ n, Ioo (-(R n)) (R n)) = univ)
    (hNorm : ∀ᵐ x ∂ν, law x (Ioo (-1 : ℝ) 1) = 1)
    (hCov : ∀ᵐ x ∂ν, ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (F n x) = d • (law x).map (fun r : ℝ => (R n)⁻¹*r))
    (hEval : ∀ s : Set ℝ, MeasurableSet s → AEMeasurable (fun x => law x s) ν) :
    ∀ᵐ x ∂ν, law x univ ≠ ∞ → law x = Measure.dirac 0 := by
  have hSmall : ∀ᵐ x ∂ν, ∀ n : ℕ, law x univ ≠ ∞ →
      law x (shrinkingHorocycleWindow n) = law x univ := by
    apply ae_all_iff.2
    intro n
    exact ae_closed_ball_mass_eq_total_of_finite ν law F hF R hR hRmono hCover hNorm hCov hEval
      (shrinkingHorocycleRadius_pos n)
  filter_upwards [hNorm,hSmall] with x hx hx'
  intro hFin
  have hLeaf := (shrinkingHorocycleWindow_antitone.measure_iInter (μ := law x)
    (fun _ => measurableSet_Icc.nullMeasurableSet) ⟨0,hx' 0 hFin ▸ hFin⟩)
  rw [iInter_shrinkingHorocycleWindow] at hLeaf
  have hMass : law x ({0} : Set ℝ) = law x univ := by
    simpa only [fun n => hx' n hFin,iInf_const] using hLeaf
  have hOne : law x ({0} : Set ℝ) = 1 := by
    have hA := measure_mono (μ := law x) (show ({0} : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 by
      exact singleton_subset_iff.mpr ⟨neg_one_lt_zero,zero_lt_one⟩)
    have hB := measure_mono (μ := law x) (subset_univ (Ioo (-1 : ℝ) 1))
    exact (hA.trans_eq hx).antisymm (hx.symm.trans_le (hB.trans_eq hMass.symm))
  have hNull : law x ({0} : Set ℝ)ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton _) (hMass.symm ▸ hFin),hMass,tsub_self]
  have hRestrict : (law x).restrict ({0} : Set ℝ) = law x :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hNull)
  rw [Measure.restrict_singleton,hOne,one_smul] at hRestrict
  exact hRestrict.symm

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- Finite normalized laws of the real diagonal action on the arithmetic
quotient are Dirac almost everywhere. -/
theorem ae_finite_atlasHorocycleLaw_eq_dirac
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (law x))
    (hCov : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (realTime p n • x) = d • (law x).map (fun r : ℝ => ((Real.exp n)⁻¹)^2*r)) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), law x univ ≠ ∞ → law x = Measure.dirac 0 := by
  let μ : Measure (SliceQuotient p) := ν
  let F (n : ℕ) (x : SliceQuotient p) := realTime p n • x
  let R (n : ℕ) := (Real.exp n)^2
  have hR (n : ℕ) : 1 ≤ R n := by
    have hExp : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp_iff.mpr (Nat.cast_nonneg n)
    exact hExp.trans (le_self_pow₀ hExp (by decide))
  have hRmono : Monotone R := by
    intro m n hmn
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (Nat.cast_le.mpr hmn)) _
  have hCover : (⋃ n, Ioo (-(R n)) (R n)) = univ := by
    rw [iUnion_eq_univ_iff]
    intro t
    obtain ⟨n,hn⟩ := exists_nat_ge |t|
    have hExp : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp_iff.mpr (Nat.cast_nonneg n)
    have ht : |t| < R n := calc
      |t| ≤ (n : ℝ) := hn
      _ < (n : ℝ) + 1 := lt_add_one _
      _ ≤ Real.exp (n : ℝ) := Real.add_one_le_exp _
      _ ≤ R n := le_self_pow₀ hExp (by decide)
    exact ⟨n,lt_of_lt_of_le (neg_lt_neg ht) (neg_abs_le t),(le_abs_self t).trans_lt ht⟩
  have hF (n : ℕ) : MeasurePreserving (F n) μ μ :=
    realDiagonalInvariant_of_coneInvariant p ν hCone
      ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
  have hNorm : ∀ᵐ x ∂μ, law x (Ioo (-1 : ℝ) 1) = 1 := hGood.mono fun _ hx => hx.2.2.1
  have hCov' : ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (F n x) = d • (law x).map (fun r : ℝ => (R n)⁻¹*r) := by
    simpa only [F,R,← inv_pow] using hCov
  exact ae_finite_law_eq_dirac_of_contracting_covariance μ law F hF R hR hRmono hCover hNorm hCov'
    (fun _ hs => aemeasurable_atlasHorocycleLaw_apply p μ A hA law hGood hs)

omit [BorelSpace (SliceQuotient p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
/-- Two points in the same upper horocycle can both have Dirac atlas laws
only when their longitudinal displacement is zero. -/
theorem eq_zero_of_same_horocycle_dirac_laws
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] (A : Set (ArithmeticHorocycleFlowbox p))
    (x : SliceQuotient p) (s : ℝ) (hWin : HasHorocycleWindowsOn p A x)
    (hx : IsAtlasHorocycleLaw p ν A x (.dirac 0))
    (hy : IsAtlasHorocycleLaw p ν A (upperUnipotent p s • x) (.dirac 0)) :
    s = 0 := by
  obtain ⟨d,hd₀,hd₁,he⟩ := atlasHorocycleLaw_upper_translate p ν A s hWin hx hy
  have hShift : Measurable (fun t : ℝ => t-s) := measurable_id.sub_const _
  have hMap : (Measure.dirac (0 : ℝ)).map (fun t : ℝ => t-s) = Measure.dirac (-s) := by
    simpa only [zero_sub] using Measure.map_dirac' hShift (0 : ℝ)
  rw [hMap] at he
  by_contra hs
  have H := congrArg (fun μ : Measure ℝ => μ ({0} : Set ℝ)) he
  change Measure.dirac (0 : ℝ) {0} = (d • Measure.dirac (-s)) {0} at H
  rw [Measure.smul_apply,smul_eq_mul] at H
  have hNeg : -s ∉ ({0} : Set ℝ) := by simp [hs]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_mem (mem_singleton _),indicator_of_notMem hNeg,mul_zero] at H
  exact one_ne_zero H


end Bugeaud

end

/- BugeaudDiracTransverseReset -/
section

/- On a compact set of Dirac horocycle laws, small transverse
displacement forces small full displacement inside a fixed compact
ambient neighborhood. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups ENNReal

variable (p : ℕ) [Fact p.Prime]

/-- The two bottom-row entries and the local-factor matrix of a
relative displacement are the data transverse to the upper horocycle. -/
def relativeHorocycleTransverse (g : Ambient p) : ℝ × ℝ × SL(2,ℚ_[p]) :=
  (g.1 1 0,g.1 1 1,g.2)

/-- Relative transverse coordinates vary continuously. -/
theorem continuous_relativeHorocycleTransverse : Continuous (relativeHorocycleTransverse p) := by
  have hReal : Continuous (fun g : Ambient p => g.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact ((_root_.continuous_apply (0 : Fin 2)).comp ((_root_.continuous_apply (1 : Fin 2)).comp hReal)).prodMk
    (((_root_.continuous_apply (1 : Fin 2)).comp ((_root_.continuous_apply (1 : Fin 2)).comp hReal)).prodMk continuous_snd)

/-- The identity fibre of the relative transverse coordinates is exactly
the real upper unipotent subgroup. -/
theorem eq_upperUnipotent_of_relativeHorocycleTransverse_eq_identity
    {g : Ambient p} (hg : relativeHorocycleTransverse p g = (0,1,1)) :
    g = upperUnipotent p (g.1 0 1) := by
  have h10 : g.1 1 0 = 0 := congrArg Prod.fst hg
  have h11 : g.1 1 1 = 1 := congrArg (Prod.fst ∘ Prod.snd) hg
  have hP : g.2 = 1 := congrArg (Prod.snd ∘ Prod.snd) hg
  have h00 : g.1 0 0 = 1 := by
    have h := g.1.prop
    rw [Matrix.det_fin_two] at h
    simpa only [h10,h11,mul_one,mul_zero,sub_zero] using h
  apply Prod.ext
  · apply Subtype.ext
    change g.1.val = Matrix.transvection (0 : Fin 2) 1 (g.1 0 1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection,Matrix.single,h00,h10,h11]
  · exact hP

variable [MeasurableSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)]

/-- A compact set with Dirac conditional laws has a uniform local
transverse separation from every prescribed large displacing element. -/
theorem exists_transverse_neighborhood_for_dirac_reset
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] (A : Set (ArithmeticHorocycleFlowbox p))
    {L : Set (SliceQuotient p)} (hL : IsCompact L)
    (hDirac : ∀ x ∈ L, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (.dirac 0))
    {H U : Set (Ambient p)} (hH : IsCompact H) (hU : IsOpen U) (hOne : 1 ∈ U) :
    ∃ V : Set (ℝ × ℝ × SL(2,ℚ_[p])), IsOpen V ∧ (0,1,1) ∈ V ∧
      ∀ x ∈ L, ∀ g ∈ H, g • x ∈ L → relativeHorocycleTransverse p g ∈ V → g ∈ U := by
  have : T2Space (SliceQuotient p) := sliceQuotient_t2Space p
  let C : Set (SliceQuotient p × Ambient p) :=
    (L ×ˢ H) ∩ {z | z.2 ∉ U ∧ z.2 • z.1 ∈ L}
  have hC : IsCompact C :=
    (hL.prod hH).inter_right
      ((hU.isClosed_compl.preimage continuous_snd).inter
        (hL.isClosed.preimage (continuous_snd.smul continuous_fst)))
  let F (z : SliceQuotient p × Ambient p) := relativeHorocycleTransverse p z.2
  have hF : Continuous F := (continuous_relativeHorocycleTransverse p).comp continuous_snd
  have hClosed : IsClosed (F '' C) := (hC.image hF).isClosed
  have hMiss : (0,1,1) ∉ F '' C := by
    rintro ⟨⟨x,g⟩,⟨⟨hx,hg⟩,hgU,hgx⟩,he⟩
    have hEq : g = upperUnipotent p (g.1 0 1) :=
      eq_upperUnipotent_of_relativeHorocycleTransverse_eq_identity p he
    have hY := (hDirac (g • x) hgx).2
    rw [hEq] at hY
    have ht := eq_zero_of_same_horocycle_dirac_laws p ν A x (g.1 0 1)
      (hDirac x hx).1 (hDirac x hx).2 hY
    have hId : g = (1 : Ambient p) := by
      rw [hEq,ht]
      have hOnePair : ((1,1) : Ambient p) = (1 : Ambient p) := rfl
      simp [upperUnipotent,hOnePair]
    exact hgU (hId.symm ▸ hOne)
  refine ⟨(F '' C)ᶜ,hClosed.isOpen_compl,hMiss,?_⟩
  intro x hx g hg hgx hTrans
  by_contra hgu
  exact hTrans ⟨(x,g),⟨⟨hx,hg⟩,hgu,hgx⟩,rfl⟩

/-- The transverse separation may be imposed by a bound on the
contracting bottom-left entry and open conditions on the neutral data. -/
theorem exists_transverse_rectangle_for_dirac_reset
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν] (A : Set (ArithmeticHorocycleFlowbox p))
    {L : Set (SliceQuotient p)} (hL : IsCompact L)
    (hDirac : ∀ x ∈ L, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (.dirac 0))
    {H U : Set (Ambient p)} (hH : IsCompact H) (hU : IsOpen U) (hOne : 1 ∈ U) :
    ∃ (δ : ℝ) (V : Set ℝ) (W : Set SL(2,ℚ_[p])),
      0 < δ ∧ IsOpen V ∧ 1 ∈ V ∧ IsOpen W ∧ 1 ∈ W ∧
      ∀ x ∈ L, ∀ g ∈ H, g • x ∈ L → |g.1 1 0| < δ → g.1 1 1 ∈ V → g.2 ∈ W → g ∈ U := by
  obtain ⟨D,hD,hD₁,hReset⟩ := exists_transverse_neighborhood_for_dirac_reset p ν A hL hDirac hH hU hOne
  have hDₙ := hD.mem_nhds hD₁
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hDₙ
  obtain ⟨A₀,hA₀,B₀,hB₀,hAB₀⟩ := hDₙ
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hB₀
  obtain ⟨V₀,hV₀,W₀,hW₀,hVW₀⟩ := hB₀
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hA₀
  obtain ⟨V,hVsub,hV,hV₁⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨W,hWsub,hW,hW₁⟩ := mem_nhds_iff.mp hW₀
  refine ⟨δ,V,W,hδ,hV,hV₁,hW,hW₁,?_⟩
  intro x hx g hg hgx hsmall h₂ h₃
  have hB : g.1 1 0 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hsmall
  exact hReset x hx g hg hgx (hAB₀ ⟨hBall hB,hVW₀ ⟨hVsub h₂,hWsub h₃⟩⟩)

end Bugeaud

end

/- BugeaudTransverseExpansion -/
section

/- The transverse rectangles used for the compact Dirac argument remain
small under every power of the expanding diagonal. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Matrix Set
open scoped MatrixGroups

/-- In the expanding real direction, the lower-left coefficient contracts,
the lower-right coefficient is fixed, and the p-adic factor is fixed. -/
theorem inverse_realTime_pow_preserves_transverse_rectangle
    (p : ℕ) [Fact p.Prime] (g : Ambient p)
    {δ : ℝ} {V : Set ℝ} {W : Set SL(2,ℚ_[p])}
    (h10 : |g.1 1 0| < δ) (h11 : g.1 1 1 ∈ V) (hp : g.2 ∈ W) (n : ℕ) :
    let a := (realTime p 1)⁻¹
    let w := a^n * g * (a^n)⁻¹
    |w.1 1 0| < δ ∧ w.1 1 1 ∈ V ∧ w.2 ∈ W := by
  let d := realTime p n
  let u := d⁻¹ * g * d
  have hBack : d * u * d⁻¹ = g := by dsimp [u]; group
  have hR := realConjugation_coordinates p n u
  have hP := padicConjugation_coordinates p n u
  change (↑((d*u*d⁻¹).1) : Matrix (Fin 2) (Fin 2) ℝ) = _ at hR
  change (d*u*d⁻¹).2 = u.2 at hP
  rw [hBack] at hR hP
  have hE : g.1 1 0 = Real.exp (2*(n : ℝ)) * u.1 1 0 := by
    simpa [scaledOffDiagonal] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hR
  have hD : g.1 1 1 = u.1 1 1 := by
    simpa [scaledOffDiagonal] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hR
  have hExp : 1 ≤ Real.exp (2*(n : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  have hBound : |u.1 1 0| ≤ |g.1 1 0| := by
    rw [hE,abs_mul,abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (abs_nonneg (u.1 1 0))
  have hU : |u.1 1 0| < δ ∧ u.1 1 1 ∈ V ∧ u.2 ∈ W :=
    ⟨hBound.trans_lt h10,hD ▸ h11,hP ▸ hp⟩
  simpa only [inv_pow,realTime_one_pow,inv_inv,d,u] using hU

end Bugeaud

end

/- BugeaudCompactLusin -/
section

/- Compact Lusin sets for an almost everywhere measurable map, with a prescribed conull condition. -/

namespace Bugeaud

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- A finite inner regular measure admits compact Lusin sets of arbitrarily small
measure complement. A prescribed almost everywhere property can hold everywhere
on the selected compact set. -/
theorem exists_isCompact_continuousOn_of_aemeasurable
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    {f : X → Y} (hf : AEMeasurable f μ) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set X, IsCompact K ∧ μ Kᶜ < ε ∧ ContinuousOn f K ∧ ∀ x ∈ K, P x := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have he : ∀ᵐ x ∂μ, f x = g x ∧ P x := hf.ae_eq_mk.and hP
  obtain ⟨N,hN,hNm,hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hGood {x : X} (hx : x ∈ Nᶜ) : f x = g x ∧ P x := by
    by_contra hb
    exact hx (hN hb)
  obtain ⟨B,hBc,_,hB⟩ := TopologicalSpace.exists_countable_basis Y
  have : Countable B := hBc.to_subtype
  let ι := Option (B ⊕ B)
  let E : ι → Set X
    | none => Nᶜ
    | some (.inl b) => g ⁻¹' b.val
    | some (.inr b) => (g ⁻¹' b.val)ᶜ
  have hEm (i : ι) : MeasurableSet (E i) := by
    cases i with
    | none => exact hNm.compl
    | some i =>
      cases i with
      | inl b => exact hg ((hB.isOpen b.property).measurableSet)
      | inr b => exact (hg ((hB.isOpen b.property).measurableSet)).compl
  obtain ⟨δ,hδ,hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ι
  choose D hDE hDc hDerr using
    fun i : ι => (hEm i).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hδ i).ne'
  let K := D none ∩ ⋂ b : B, D (some (.inl b)) ∪ D (some (.inr b))
  have hKx : ∀ b : B, K ⊆ D (some (.inl b)) ∪ D (some (.inr b)) :=
    fun b => inter_subset_right.trans (iInter_subset _ b)
  have hKgood {x : X} (hx : x ∈ K) : f x = g x ∧ P x := hGood (hDE none hx.1)
  have hKc : IsCompact K :=
    (hDc none).inter_right (isClosed_iInter fun b => (hDc _).isClosed.union (hDc _).isClosed)
  have hCover : Kᶜ ⊆ N ∪ ⋃ i, E i \ D i := by
    intro x hx
    by_contra hmiss
    have hDmem (i : ι) (hi : x ∈ E i) : x ∈ D i := by
      by_contra hni
      exact hmiss (Or.inr (mem_iUnion.mpr ⟨i,hi,hni⟩))
    refine hx ⟨hDmem none (fun hn => hmiss (Or.inl hn)),mem_iInter.mpr fun b => ?_⟩
    by_cases h : x ∈ g ⁻¹' b.val
    · exact Or.inl (hDmem (some (.inl b)) h)
    · exact Or.inr (hDmem (some (.inr b)) h)
  have hLoss : μ Kᶜ < ε := calc
    μ Kᶜ ≤ μ (N ∪ ⋃ i, E i \ D i) := measure_mono hCover
    _ ≤ μ N + μ (⋃ i, E i \ D i) := measure_union_le _ _
    _ = μ (⋃ i, E i \ D i) := by rw [hNull,zero_add]
    _ ≤ ∑' i, μ (E i \ D i) := measure_iUnion_le _
    _ ≤ ∑' i, δ i := ENNReal.tsum_le_tsum fun i => (hDerr i).le
    _ < ε := hδsum
  refine ⟨K,hKc,hLoss,?_,fun x hx => (hKgood hx).2⟩
  refine (hB.continuousOn_iff.mpr fun b hb => ?_).congr (fun _ hx => (hKgood hx).1)
  let j : B := ⟨b,hb⟩
  refine ⟨(D (some (.inr j)))ᶜ,(hDc _).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun h => hDE (some (.inr j)) h hx.1,hx.2⟩
  · intro hx
    rcases hKx j hx.2 with h | h
    · exact ⟨hDE (some (.inl j)) h,hx.2⟩
    · exact (hx.1 h).elim

end Bugeaud

end

/- BugeaudHorocycleLusin -/
section

/- A countable determining family of evaluations for the locally finite
horocycle laws and its compact sets of continuity. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- Every closed centered integer window is tested on rational lower half-lines. -/
noncomputable def horocycleLawCode (μ : Measure ℝ) (i : ℕ × ℚ) : ℝ≥0∞ :=
  μ (Iic (i.2 : ℝ) ∩ Icc (-(i.1 : ℝ)) i.1)

/-- The countable code determines the entire locally finite measure. -/
theorem horocycleLawCode_inj {μ ξ : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] (hCode : horocycleLawCode μ = horocycleLawCode ξ) : μ = ξ := by
  let I (n : ℕ) := Icc (-(n : ℝ)) n
  have hCover : (⋃ n, I n) = univ := by
    rw [iUnion_eq_univ_iff]
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    exact ⟨n, le_trans (neg_le_neg hn) (neg_abs_le x), (le_abs_self x).trans hn⟩
  have hRestrict (n : ℕ) : μ.restrict (I n) = ξ.restrict (I n) := by
    have : IsFiniteMeasure (μ.restrict (I n)) :=
      isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top).ne
    refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat
      Real.isPiSystem_Iic_rat ?_ ?_
    · intro s hs
      obtain ⟨q,hq⟩ := mem_iUnion.mp hs
      obtain rfl := mem_singleton_iff.mp hq
      rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
      exact congrFun hCode (n,q)
    · rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ]
      have h := congrFun hCode (n,(n : ℚ))
      change μ (Iic (((n : ℚ) : ℝ)) ∩ I n) = ξ (Iic (((n : ℚ) : ℝ)) ∩ I n) at h
      rwa [Rat.cast_natCast,inter_eq_right.mpr (fun _ hx => hx.2)] at h
  have H := Measure.restrict_iUnion_congr.2 hRestrict
  rwa [hCover,Measure.restrict_univ,Measure.restrict_univ] at H

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- On compact sets of arbitrarily large measure every canonical evaluation is
jointly continuous as a map into a countable product. The sets may be chosen
inside any specified conull family of good points. -/
theorem exists_isCompact_continuousOn_horocycleLawCode
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    {P : SliceQuotient p → Prop} (hP : ∀ᵐ x ∂ν, P x)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set (SliceQuotient p), IsCompact K ∧ ν Kᶜ < ε ∧
      ContinuousOn (fun x => horocycleLawCode (law x)) K ∧
      ∀ x ∈ K, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x) ∧ P x := by
  have : PolishSpace (SliceQuotient p) := sliceQuotient_polish p
  have hMeas : AEMeasurable (fun x => horocycleLawCode (law x)) ν := by
    apply aemeasurable_pi_lambda
    intro i
    exact aemeasurable_atlasHorocycleLaw_apply p ν A hA law hGood
      (measurableSet_Iic.inter measurableSet_Icc)
  have hCombined : ∀ᵐ x ∂ν,
      HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x) ∧ P x := by
    filter_upwards [hGood,hP] with x hx hx'
    exact ⟨hx.1,hx.2,hx'⟩
  exact exists_isCompact_continuousOn_of_aemeasurable ν hMeas hCombined hε

end Bugeaud

end

/- BugeaudProjectivePeriods -/
section

/- Projective translation periods of a locally finite measure on the
real line, as used for conditional measures along horocycles. -/

namespace Bugeaud

open Set MeasureTheory Filter Function
open scoped CompactlySupported ENNReal Topology

private def translate (t : ℝ) (x : ℝ) : ℝ := x+t

private theorem continuous_translate (t : ℝ) : Continuous (translate t) := continuous_add_const t

private theorem translate_map_zero (μ : Measure ℝ) : μ.map (translate 0) = μ := by
  rw [show translate 0 = id from funext fun x => add_zero x,Measure.map_id]

private theorem translate_map_add (μ : Measure ℝ) (s t : ℝ) :
    μ.map (translate (s+t)) = (μ.map (translate s)).map (translate t) := by
  rw [Measure.map_map (continuous_translate t).measurable (continuous_translate s).measurable]
  congr 1
  funext x
  exact (add_assoc x s t).symm

/-- Translation distances that preserve a locally finite measure up to a
finite and strictly positive scalar. -/
def projectiveTranslationPeriods (μ : Measure ℝ) : AddSubgroup ℝ where
  carrier := {t | ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ.map (translate t) = c • μ}
  zero_mem' := ⟨1,one_ne_zero,ENNReal.one_ne_top,by rw [translate_map_zero,one_smul]⟩
  add_mem' := by
    rintro s t ⟨a,ha,ha',hs⟩ ⟨b,hb,hb',ht⟩
    refine ⟨a*b,mul_ne_zero ha hb,ENNReal.mul_ne_top ha' hb',?_⟩
    rw [translate_map_add,hs,Measure.map_smul,ht,smul_smul]
  neg_mem' := by
    rintro s ⟨a,ha,ha',hs⟩
    refine ⟨a⁻¹,ENNReal.inv_ne_zero.mpr ha',ENNReal.inv_ne_top.mpr ha,?_⟩
    have h := congrArg (Measure.map (translate (-s))) hs
    rw [← translate_map_add,add_neg_cancel,Measure.map_smul] at h
    rw [translate_map_zero] at h
    have he : μ = a • μ.map (translate (-s)) := h
    have hf := congrArg (fun m : Measure ℝ => a⁻¹ • m) he.symm
    simpa only [smul_smul,ENNReal.inv_mul_cancel ha ha',one_smul] using hf


end Bugeaud

end

/- BugeaudArithmeticShearingLimit -/
section

/- Passing synchronized arithmetic horocycle pairs to a genuine
projective period. Compactness of the two basepoints and displacement
allows the shearing error to be measured in the ambient group. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

/-- Equal continuous labels survive the limit of compact pairs
whose group displacement is arbitrarily close to the identity. -/
theorem exists_exact_shearing_pair_of_near_identity
    {G X S M : Type*} [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace M] [T2Space X] [T2Space M] [Monoid G] [MulAction G X] [ContinuousSMul G X]
    {K : Set X} (hK : IsCompact K) {A : Set S} (hA : IsCompact A)
    {N : X × S → X} (hN : Continuous N) {L : X → M} (hL : ContinuousOn L K)
    (hApprox : ∀ O : Set G, IsOpen O → (1 : G) ∈ O →
      ∃ x ∈ K, ∃ y ∈ K, ∃ s ∈ A, ∃ g ∈ O, y = g • N (x,s) ∧ L x = L y) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ s ∈ A, y = N (x,s) ∧ L x = L y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let Z := G × K × K × A
  let x (z : Z) : K := z.2.1
  let y (z : Z) : K := z.2.2.1
  let s (z : Z) : A := z.2.2.2
  let E : Set Z := {z | ((y z : K) : X) = z.1 • N ((x z : K),s z) ∧ L (x z) = L (y z)}
  have hx : Continuous x := continuous_fst.comp continuous_snd
  have hy : Continuous y := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hs : Continuous s := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hL' : Continuous (fun z : K => L z) := continuousOn_iff_continuous_domRestrict.mp hL
  have hN' : Continuous (fun z : Z => N ((x z : K),s z)) :=
    hN.comp ((continuous_subtype_val.comp hx).prodMk (continuous_subtype_val.comp hs))
  have hEc : IsClosed E :=
    (isClosed_eq (continuous_subtype_val.comp hy) (continuous_fst.smul hN')).inter
      (isClosed_eq (hL'.comp hx) (hL'.comp hy))
  let C := (Prod.fst : Z → G) '' E
  have hC : IsClosed C := isClosedMap_fst_of_compactSpace E hEc
  have hOne : (1 : G) ∈ C := by
    by_contra hMiss
    obtain ⟨u,hu,v,hv,a,ha,g,hg,hEq,hLuv⟩ := hApprox Cᶜ hC.isOpen_compl hMiss
    exact hg ⟨(g,⟨u,hu⟩,⟨v,hv⟩,⟨a,ha⟩),⟨hEq,hLuv⟩,rfl⟩
  obtain ⟨z,hz,hz₁⟩ := hOne
  change ((y z : K) : X) = z.1 • N ((x z : K),s z) ∧ L (x z) = L (y z) at hz
  refine ⟨x z,(x z).property,y z,(y z).property,s z,(s z).property,?_,hz.2⟩
  rw [hz₁,one_smul] at hz
  exact hz.1

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)]

/-- Quantitative near shears inside a compact Lusin set produce a
nonzero projective period of one of the actual normalized leaf laws. -/
theorem exists_projective_period_of_approximate_arithmetic_shears
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (law : SliceQuotient p → Measure ℝ)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) {S : Set ℝ} (hS : IsCompact S) (hS₀ : 0 ∉ S)
    (hCode : ContinuousOn (fun x => horocycleLawCode (law x)) K)
    (hGood : ∀ x ∈ K, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    (hApprox : ∀ O : Set (Ambient p), IsOpen O → (1 : Ambient p) ∈ O →
      ∃ x ∈ K, ∃ y ∈ K, ∃ s ∈ S, ∃ g ∈ O,
        y = g • (upperUnipotent p s • x) ∧ law x = law y) :
    ∃ x ∈ K, ∃ t ∈ projectiveTranslationPeriods (law x), 0 < t := by
  have : PolishSpace (SliceQuotient p) := sliceQuotient_polish p
  let N (u : SliceQuotient p × ℝ) : SliceQuotient p := upperUnipotent p u.2 • u.1
  have hN : Continuous N := continuous_upperUnipotent_action p
  have hApproxCode : ∀ O : Set (Ambient p), IsOpen O → (1 : Ambient p) ∈ O →
      ∃ x ∈ K, ∃ y ∈ K, ∃ s ∈ S, ∃ g ∈ O,
        y = g • N (x,s) ∧ horocycleLawCode (law x) = horocycleLawCode (law y) := by
    intro O hO hOne
    obtain ⟨x,hx,y,hy,s,hs,g,hg,he,hl⟩ := hApprox O hO hOne
    exact ⟨x,hx,y,hy,s,hs,g,hg,he,congrArg horocycleLawCode hl⟩
  obtain ⟨x,hx,y,hy,s,hs,hShear,hEq⟩ :=
    exists_exact_shearing_pair_of_near_identity hK hS hN hCode hApproxCode
  have hX := hGood x hx
  have hY := hGood y hy
  have : IsFiniteMeasureOnCompacts (law x) := hX.2.1
  have hSame : law x = law y := horocycleLawCode_inj hEq
  change y = upperUnipotent p s • x at hShear
  rw [hShear] at hY
  obtain ⟨d,hd,hdf,hPr⟩ := atlasHorocycleLaw_upper_translate p ν A s hX.1 hX.2 hY.2
  have hMinus : -s ∈ projectiveTranslationPeriods (law x) := by
    refine ⟨d⁻¹,ENNReal.inv_ne_zero.mpr hdf,ENNReal.inv_ne_top.mpr hd.ne',?_⟩
    have H := congrArg (fun m : Measure ℝ => d⁻¹ • m) hPr
    rw [smul_smul,ENNReal.inv_mul_cancel hd.ne' hdf,one_smul,← hShear,← hSame] at H
    change (law x).map (fun t => t + -s) = _
    simpa only [sub_eq_add_neg] using H.symm
  have hNonzero : s ≠ 0 := fun h => hS₀ (h ▸ hs)
  rcases hNonzero.lt_or_gt with hneg | hpos
  · exact ⟨x,hx,-s,hMinus,neg_pos.mpr hneg⟩
  · exact ⟨x,hx,s,neg_neg s ▸ (projectiveTranslationPeriods (law x)).neg_mem hMinus,hpos⟩

end Bugeaud

end

/- BugeaudHorocycleSupport -/
section

/- The leaf laws of a measure concentrated on a closed set are
concentrated on the part of their horocycles in that closed set. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

private theorem ae_localHorocycleLaw_null_off_closedSet
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    {S : Set (SliceQuotient p)} (hS : IsClosed S) (hνS : ν Sᶜ = 0)
    (B : ArithmeticHorocycleFlowbox p) :
    ∀ᵐ x ∂ν, ∀ q : B.domain p, B.chart p q = x →
      localHorocycleLaw p ν B q ((fun t : ℝ => upperUnipotent p t • x) ⁻¹' Sᶜ) = 0 := by
  let e := B.chart p
  let f := arithmeticHorocycleChart p B.center
  let μ := arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal
  let κ := horizontalLeafKernel μ
  let D := f ⁻¹' Sᶜ
  let ω := ν.comap e
  have he : MeasurableEmbedding e := B.isOpenEmbedding.measurableEmbedding
  have hf : Continuous f := continuous_arithmeticHorocycleChart p B.center
  have hDm : MeasurableSet D := hf.measurable hS.measurableSet.compl
  have hμ : μ D = 0 := by
    have H := arithmeticFlowboxMeasure_push p ν B.center B.transverse B.longitudinal B.isOpenEmbedding
    change μ.map f = ν.restrict (range e) at H
    rw [← Measure.map_apply hf.measurable hS.measurableSet.compl,H]
    exact le_antisymm ((Measure.le_iff'.mp Measure.restrict_le_self Sᶜ).trans_eq hνS) bot_le
  have hLin : ∫⁻ z, κ z (Prod.mk z ⁻¹' D) ∂(μ.map Prod.fst) = 0 := by
    rwa [← Measure.compProd_apply hDm,horizontalLeafKernel_disintegrates]
  have hCond : ∀ᵐ z ∂(μ.map Prod.fst), κ z (Prod.mk z ⁻¹' D) = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hDm)).mp hLin
  have hCond' := ae_of_ae_map measurable_fst.aemeasurable hCond
  have hCoord : ∀ᵐ q ∂ω, κ q.val.1 (Prod.mk q.val.1 ⁻¹' D) = 0 :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable hCond'
  have hAt : ∀ᵐ q ∂ω, ∀ q' : B.domain p, e q' = e q →
      κ q'.val.1 (Prod.mk q'.val.1 ⁻¹' D) = 0 := by
    filter_upwards [hCoord] with q hq q' heq
    rwa [he.injective heq]
  have hImg : ∀ᵐ x ∂(ω.map e), ∀ q : B.domain p, e q = x →
      κ q.val.1 (Prod.mk q.val.1 ⁻¹' D) = 0 := he.ae_map_iff.mpr hAt
  rw [show ω.map e = ν.restrict (range e) from he.map_comap ν,
    ae_restrict_iff' he.measurableSet_range] at hImg
  filter_upwards [hImg] with x hx q hq
  let F (t : ℝ) := upperUnipotent p t • x
  have hF : Continuous F :=
    (continuous_upperUnipotent p).smul continuous_const
  have hPre : (fun t : ℝ => t-q.val.2) ⁻¹' (F ⁻¹' Sᶜ) = Prod.mk q.val.1 ⁻¹' D := by
    ext t
    change upperUnipotent p (t-q.val.2) • x ∈ Sᶜ ↔ f (q.val.1,t) ∈ Sᶜ
    rw [← hq,arithmeticHorocycleChart_translate]
    simp only [add_sub_cancel]
    rfl
  change (κ q.val.1).map (fun t : ℝ => t-q.val.2) (F ⁻¹' Sᶜ) = 0
  have hShift : Measurable (fun t : ℝ => t-q.val.2) := measurable_id.sub_const _
  rw [Measure.map_apply hShift (hF.measurable hS.measurableSet.compl),hPre]
  exact hx ⟨q,hq⟩ q hq

/-- Almost every globally glued leaf law can be supported only over the
original closed full-measure set. The assertion holds for every point
of each such local support. -/
theorem ae_atlasHorocycleLaw_support_maps_into_closedSet
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    {S : Set (SliceQuotient p)} (hS : IsClosed S) (hνS : ν Sᶜ = 0)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x)) :
    ∀ᵐ x ∂ν, ∀ t ∈ (law x).support, upperUnipotent p t • x ∈ S := by
  have : Countable A := hA.to_subtype
  have hLoc := ae_all_iff.2 (fun B : A => ae_localHorocycleLaw_null_off_closedSet p ν hS hνS B.val)
  filter_upwards [hGood,hLoc] with x hx hLocx
  let I (n : ℕ) := Ioo (-(n+1 : ℝ)) (n+1 : ℝ)
  let F (t : ℝ) := upperUnipotent p t • x
  let D := F ⁻¹' Sᶜ
  have hF : Continuous F := (continuous_upperUnipotent p).smul continuous_const
  have hDm : MeasurableSet D := hF.measurable hS.measurableSet.compl
  have hEach (n : ℕ) : law x (D ∩ I n) = 0 := by
    obtain ⟨B,hB,q,hq,hFit⟩ := hx.1 n
    let η := localHorocycleLaw p ν B q
    have hLocal := hLocx ⟨B,hB⟩ q hq
    have hEq := hx.2.2.2.2 n B hB q hq hFit
    change (law x).restrict (I n) = (η (Ioo (-1 : ℝ) 1))⁻¹ • η.restrict (I n) at hEq
    rw [← Measure.restrict_apply hDm,hEq,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hDm,
      measure_mono_null inter_subset_left hLocal,mul_zero]
  have hCover : (⋃ n, I n) = univ := by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  have hDistribute : (⋃ n, D ∩ I n) = D := by rw [← inter_iUnion,hCover,inter_univ]
  have hNull : law x D = 0 := by
    rw [← hDistribute]
    exact measure_iUnion_null hEach
  have hAE : F ⁻¹' S ∈ ae (law x) := mem_ae_iff.mpr hNull
  exact fun t ht => support_subset_of_isClosed (hS.preimage hF) hAE ht

end Bugeaud

end

/- BugeaudCompactPeriodObstruction -/
section

/- One projective period already obstructs compact support for the
diagonal action in the arithmetic quotient. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups Topology

private theorem projective_period_maps_support {μ : Measure ℝ} {a : ℝ}
    (ha : a ∈ projectiveTranslationPeriods μ) :
    MapsTo (fun t : ℝ => t+a) μ.support μ.support := by
  obtain ⟨d,_,_,hd⟩ := ha
  change μ.map (fun t : ℝ => t+a) = d • μ at hd
  intro t ht
  apply (mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨V,hVU,hVo,hV⟩ := mem_nhds_iff.mp hU
  let F (u : ℝ) := u+a
  have hF : Continuous F := continuous_add_const _
  have hVm := (hVo.preimage hF).mem_nhds hV
  have hPos := (mem_support_iff_forall _).mp ht _ hVm
  rw [← Measure.map_apply hF.measurable hVo.measurableSet,hd,Measure.smul_apply,smul_eq_mul] at hPos
  have hVpos : 0 < μ V := by
    by_contra! h
    rw [show μ V = 0 from h.antisymm bot_le,mul_zero] at hPos
    exact (lt_irrefl 0 hPos)
  exact hVpos.trans_le (measure_mono hVU)

private theorem diag_mul_upperUnipotent (p : ℕ) [Fact p.Prime] (a : ℝ) (ha : a ≠ 0) (s : ℝ) :
    ((diag2 a ha,1) : Ambient p) * upperUnipotent p s =
      upperUnipotent p (a^2*s) * ((diag2 a ha,1) : Ambient p) := by
  apply Prod.ext
  · apply Subtype.ext
    change (diag2 a ha * Matrix.SpecialLinearGroup.transvection
      (i := (0 : Fin 2)) (j := 1) zero_ne_one s).val =
      (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1)
        zero_ne_one (a^2*s) * diag2 a ha).val
    rw [coe_mul,coe_mul,diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals field_simp [ha]
  · rfl

private theorem tendsto_floor_times_width {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hZero : Tendsto w atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n => (⌊s / w n⌋ : ℝ) * w n) atTop (𝓝 s) := by
  have hLower (n : ℕ) : s - w n ≤ (⌊s / w n⌋ : ℝ) * w n := by
    have h := (div_lt_iff₀ (hw n)).mp (Int.lt_floor_add_one (s / w n))
    linarith [show ((⌊s / w n⌋ : ℝ) + 1) * w n = (⌊s / w n⌋ : ℝ)*w n + w n by ring]
  have hUpper (n : ℕ) : (⌊s / w n⌋ : ℝ) * w n ≤ s :=
    (le_div_iff₀ (hw n)).mp (Int.floor_le (s / w n))
  exact (by simpa only [sub_zero] using tendsto_const_nhds.sub hZero : Tendsto
    (fun n => s - w n) atTop (𝓝 s)).squeeze tendsto_const_nhds hLower hUpper

variable (p : ℕ) [Fact p.Prime]

/-- In a compact real-diagonal-invariant set, no upper horocycle
contains the full arithmetic progression with any positive spacing. -/
theorem no_upper_horocycle_grid_in_compact_diagonal_set
    {S : Set (SliceQuotient p)} (hS : IsCompact S)
    (hDiag : ∀ r : {s : ℝ // 0 < s}, MapsTo (realDiagonalAction p r) S S)
    (x : SliceQuotient p) {t : ℝ} (ht : 0 < t)
    (hGrid : ∀ k : ℤ, upperUnipotent p ((k : ℝ)*t) • x ∈ S) : False := by
  have : T2Space (SliceQuotient p) := sliceQuotient_t2Space p
  let a (n : ℕ) : ℝ := ((1 : ℝ) / 2)^n
  have ha (n : ℕ) : 0 < a n := pow_pos (by norm_num) _
  let w (n : ℕ) := (a n)^2*t
  have hw (n : ℕ) : 0 < w n := mul_pos (pow_pos (ha n) _) ht
  have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have hw₀ : Tendsto w atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] using (ha₀.pow 2).mul_const t
  let y (n : ℕ) := realDiagonalAction p ⟨a n,ha n⟩ x
  have hPoint : x ∈ S := by
    have H := hGrid 0
    have hOne : ((1,1) : Ambient p) = (1 : Ambient p) := rfl
    simpa [upperUnipotent,hOne] using H
  have hy (n : ℕ) : y n ∈ S := hDiag _ hPoint
  have hScaled (n : ℕ) (k : ℤ) : upperUnipotent p ((k : ℝ)*w n) • y n ∈ S := by
    have H := hDiag ⟨a n,ha n⟩ (hGrid k)
    change (((diag2 (a n) (ha n).ne',1) : Ambient p) •
      (upperUnipotent p ((k : ℝ)*t) • x)) ∈ S at H
    rw [← mul_smul,diag_mul_upperUnipotent, mul_smul] at H
    have hSc : (a n)^2*((k : ℝ)*t) = (k : ℝ)*w n := by dsimp [w]; ring
    rwa [hSc] at H
  have hMap : map y atTop ≤ 𝓟 S := by
    rw [le_principal_iff]
    change y ⁻¹' S ∈ (atTop : Filter ℕ)
    exact Eventually.of_forall hy
  obtain ⟨y₀,hy₀,hCl⟩ := hS.exists_mapClusterPt (u := y) (f := atTop) hMap
  obtain ⟨U,hU,hLim⟩ := mapClusterPt_iff_ultrafilter.mp hCl
  have hOrbit (s : ℝ) : upperUnipotent p s • y₀ ∈ S := by
    let b (n : ℕ) := (⌊s / w n⌋ : ℝ)*w n
    have hb : Tendsto b U (𝓝 s) := (tendsto_floor_times_width hw hw₀ s).mono_left hU
    have hAll (n : ℕ) : upperUnipotent p (b n) • y n ∈ S := hScaled n ⌊s / w n⌋
    have hAct : Tendsto (fun n => upperUnipotent p (b n) • y n) U
        (𝓝 (upperUnipotent p s • y₀)) :=
      ((continuous_upperUnipotent p).continuousAt.tendsto.comp hb).smul hLim
    exact hS.isClosed.mem_of_tendsto hAct (Eventually.of_forall hAll)
  obtain ⟨r,s,hs⟩ := upper_diagonal_orbit_escapes_compact p hS y₀
  exact hs (hDiag r (hOrbit s))

/-- A locally finite horocycle law supported over a compact invariant
set cannot have any positive projective period. -/
theorem no_positive_period_of_horocycle_support_in_compact_diagonal_set
    {S : Set (SliceQuotient p)} (hS : IsCompact S)
    (hDiag : ∀ r : {s : ℝ // 0 < s}, MapsTo (realDiagonalAction p r) S S)
    (x : SliceQuotient p) (law : Measure ℝ) (hZero : 0 ∈ law.support)
    (hSupport : ∀ u ∈ law.support, upperUnipotent p u • x ∈ S)
    {t : ℝ} (ht : 0 < t) (hPeriod : t ∈ projectiveTranslationPeriods law) : False := by
  apply no_upper_horocycle_grid_in_compact_diagonal_set p hS hDiag x ht
  intro k
  have hK := (projectiveTranslationPeriods law).zsmul_mem hPeriod k
  rw [zsmul_eq_mul] at hK
  apply hSupport
  simpa only [zero_add] using projective_period_maps_support hK hZero

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- The support of a compactly supported cone-invariant probability is
itself compact, diagonal invariant, and contains almost all leaf supports. -/
theorem compact_diagonal_support_contains_horocycleLaw
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (law x)) :
    let S := (ν : Measure (SliceQuotient p)).support
    IsCompact S ∧ (∀ r : {s : ℝ // 0 < s}, MapsTo (realDiagonalAction p r) S S) ∧
      ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∀ u ∈ (law x).support,
        upperUnipotent p u • x ∈ S := by
  have : PolishSpace (SliceQuotient p) := sliceQuotient_polish p
  let μ : Measure (SliceQuotient p) := ν
  let S := μ.support
  have hSClosed : IsClosed S := isClosed_support
  have hKae : K ∈ ae μ := by
    apply mem_ae_iff.mpr
    rw [measure_compl hK.isClosed.measurableSet (measure_ne_top μ _),measure_univ,hνK,tsub_self]
  have hSc : IsCompact S := hK.of_isClosed_subset hSClosed (support_subset_of_isClosed hK.isClosed hKae)
  have hSae : S ∈ ae μ := support_mem_ae
  have hD (r : {s : ℝ // 0 < s}) : MapsTo (realDiagonalAction p r) S S := by
    have hCont : Continuous (realDiagonalAction p r) := continuous_const_smul _
    have hPres := realDiagonalInvariant_of_coneInvariant p ν hCone r
    exact support_subset_of_isClosed (hSClosed.preimage hCont) (hPres.quasiMeasurePreserving.ae hSae)
  exact ⟨hSc,hD,ae_atlasHorocycleLaw_support_maps_into_closedSet p μ hSClosed (mem_ae_iff.mp hSae)
    A hA law hGood⟩

omit [BorelSpace (SliceQuotient p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
/-- Synchronized approximate shearing in a compact Lusin set contradicts
compact diagonal trapping of the actual leaf supports. -/
theorem compact_diagonal_support_rules_out_approximate_shears
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (law : SliceQuotient p → Measure ℝ)
    {S : Set (SliceQuotient p)} (hS : IsCompact S)
    (hDiag : ∀ r : {s : ℝ // 0 < s}, MapsTo (realDiagonalAction p r) S S)
    {L : Set (SliceQuotient p)} (hL : IsCompact L)
    {T : Set ℝ} (hT : IsCompact T) (hT₀ : 0 ∉ T)
    (hCode : ContinuousOn (fun x => horocycleLawCode (law x)) L)
    (hGood : ∀ x ∈ L, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    (hSupport : ∀ x ∈ L, ∀ u ∈ (law x).support, upperUnipotent p u • x ∈ S)
    (hApprox : ∀ O : Set (Ambient p), IsOpen O → (1 : Ambient p) ∈ O →
      ∃ x ∈ L, ∃ y ∈ L, ∃ s ∈ T, ∃ g ∈ O,
        y = g • (upperUnipotent p s • x) ∧ law x = law y) : False := by
  obtain ⟨x,hx,t,ht,hpos⟩ :=
    exists_projective_period_of_approximate_arithmetic_shears p ν A law hL hT hT₀ hCode hGood hApprox
  exact no_positive_period_of_horocycle_support_in_compact_diagonal_set p hS hDiag x (law x)
    (hGood x hx).2.2.2.1 (hSupport x hx) hpos ht

end Bugeaud

end

/- BugeaudEntropyInverse -/
section

/-
Entropy of an invertible measure-preserving map is unchanged by
reversing the direction of time.
-/

namespace Bugeaud

open Function MeasureTheory Set
open scoped ENNReal

variable {X ι : Type*} [MeasurableSpace X]

private def reverseWords (n : ℕ) : Equiv.Perm (Fin n → ι) where
  toFun w t := w t.rev
  invFun w t := w t.rev
  left_inv w := funext fun t => by simp
  right_inv w := funext fun t => by simp

private theorem inverse_iterate_after_forward (e : X ≃ᵐ X) (n : ℕ) (t : Fin (n+1)) (x : X) :
    ((e.symm : X → X)^[t.val]) (((e : X → X)^[n]) x) = (((e : X → X)^[t.rev.val]) x) := by
  have hsum : t.val + t.rev.val = n := by
    change t.val + (n+1-(t.val+1)) = n
    have ht := t.isLt
    omega
  have hinv : LeftInverse (e.symm : X → X) (e : X → X) := e.symm_apply_apply
  have h := congrArg (fun m : ℕ => ((e : X → X)^[m]) x) hsum.symm
  change (((e : X → X)^[n]) x) = (((e : X → X)^[t.val+t.rev.val]) x) at h
  rw [h,iterate_add_apply]
  exact hinv.iterate t.val _

private theorem inverse_itineraryCell_preimage (e : X ≃ᵐ X) (P : ι → Set X) (n : ℕ)
    (w : Fin (n+1) → ι) :
    ((e : X → X)^[n]) ⁻¹' itineraryCell (e.symm : X → X) P w =
      itineraryCell (e : X → X) P (reverseWords (n+1) w) := by
  ext x
  simp only [itineraryCell,mem_preimage,mem_iInter,inverse_iterate_after_forward]
  constructor
  · intro h t
    change (((e : X → X)^[t.val]) x) ∈ P (w t.rev)
    simpa only [Fin.rev_rev] using h t.rev
  · intro h t
    have h' := h t.rev
    change (((e : X → X)^[t.rev.val]) x) ∈ P (w t.rev.rev) at h'
    rwa [Fin.rev_rev] at h'

private theorem finiteCellEntropy_inverse_itineraries [Fintype ι]
    (e : X ≃ᵐ X) (ν : ProbabilityMeasure X) (he : MeasurePreserving e (ν : Measure X) ν)
    (P : ι → Set X) (hm : ∀ i, MeasurableSet (P i)) (n : ℕ) :
    finiteCellEntropy (itineraryCell (e.symm : X → X) P (n := n+1)) ν =
      finiteCellEntropy (itineraryCell (e : X → X) P (n := n+1)) ν := by
  unfold finiteCellEntropy
  calc
    (∑ w : Fin (n+1) → ι, Real.negMulLog
        (((ν : Measure X) (itineraryCell (e.symm : X → X) P w)).toReal)) =
        ∑ w : Fin (n+1) → ι, Real.negMulLog
          (((ν : Measure X) (itineraryCell (e : X → X) P ((reverseWords (n+1)) w))).toReal) := by
      apply Finset.sum_congr rfl
      intro w _
      have h := (he.iterate n).measure_preimage
        (itineraryCell_measurable (e.symm : X → X) e.symm.measurable P hm w).nullMeasurableSet
      rw [inverse_itineraryCell_preimage e P n w] at h
      rw [h]
    _ = _ := Equiv.sum_comp (reverseWords (n+1)) (fun w : Fin (n+1) → ι =>
      Real.negMulLog (((ν : Measure X) (itineraryCell (e : X → X) P w)).toReal))

theorem itineraryEntropyRate_inverse_eq [Fintype ι]
    (e : X ≃ᵐ X) (ν : ProbabilityMeasure X) (he : MeasurePreserving e (ν : Measure X) ν)
    (P : ι → Set X) (hm : ∀ i, MeasurableSet (P i)) :
    itineraryEntropyRate (e.symm : X → X) P ν = itineraryEntropyRate (e : X → X) P ν := by
  unfold itineraryEntropyRate
  simp only [finiteCellEntropy_inverse_itineraries e ν he P hm]

/-- Inverse maps have equal entropy under an invariant probability. -/
theorem measureEntropy_inverse_eq
    (e : X ≃ᵐ X) (ν : ProbabilityMeasure X) (he : MeasurePreserving e (ν : Measure X) ν) :
    measureEntropy (e.symm : X → X) ν = measureEntropy (e : X → X) ν := by
  unfold measureEntropy
  exact iSup_congr fun k => iSup_congr fun P => iSup_congr fun hP => iSup_congr fun hm =>
    itineraryEntropyRate_inverse_eq e ν he P hm

end Bugeaud

end

/- BugeaudFiniteEntropyCombination -/
section

/-
Affinity of metric entropy for arbitrary finite probability mixtures.
-/

namespace Bugeaud

open Finset MeasureTheory Set
open scoped ENNReal

variable {X J : Type*} [MeasurableSpace X]


end Bugeaud

end

/- BugeaudKernelBarycenters -/
section

/-
Markov kernel barycenters of stationary probabilities, with finite
mixtures and bounds on linear moment tests.
-/

namespace Bugeaud

open Finset Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]


open scoped BoundedContinuousFunction NNReal Topology

variable [TopologicalSpace Y] [BorelSpace Y]


end Bugeaud

end

/- BugeaudBarycenterEntropy -/
section

/-
Entropy of a kernel barycenter and of its finite conditional mixtures.
-/

namespace Bugeaud

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology ProbabilityTheory

variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]


end Bugeaud

end

/- BugeaudKernelCompactSupport -/
section

/-
The zero-entropy barycenter implication passes from an invariant compact
subspace to the ambient measurable dynamical system.
-/

namespace Bugeaud

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]


omit [MeasurableSpace X] in
theorem measurePreserving_of_embedding_map [MeasurableSpace Z]
    (j : Z → Y) (hj : MeasurableEmbedding j) (f : Z → Z) (hf : Measurable f)
    (T : Y → Y) (h : Semiconj j f T) (ρ : ProbabilityMeasure Z)
    (hρ : MeasurePreserving T (ρ.map hj.measurable.aemeasurable : Measure Y)
      (ρ.map hj.measurable.aemeasurable : Measure Y)) :
    MeasurePreserving f (ρ : Measure Z) ρ := by
  refine ⟨hf,hj.map_injective ?_⟩
  rw [Measure.map_map hj.measurable hf,h.comp_eq,← Measure.map_map hρ.measurable hj.measurable]
  exact hρ.map_eq


end Bugeaud

end

/- BugeaudDiracEntropy -/
section

/- In a compact cone probability, Dirac upper-horocycle laws force
zero real-diagonal entropy. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set Topology TopologicalSpace
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

theorem real_entropy_zero_of_ae_atlasHorocycleLaw_dirac
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (hDirac : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (.dirac 0)) :
    measureEntropy (realTimeOneAction p) ν = 0 := by
  let : PolishSpace (SliceQuotient p) := sliceQuotient_polish p
  let μ : Measure (SliceQuotient p) := ν
  let S := μ.support
  obtain ⟨hS,hInv,_⟩ := compact_diagonal_support_contains_horocycleLaw p ν hCone hK hνK A hA
    (fun _ => .dirac 0) hDirac
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hSae : ∀ᵐ x ∂μ, x ∈ S := support_mem_ae
  have hMassS : μ S = 1 := by
    have h := measure_add_measure_compl (μ := μ) hSm
    have hCompl : μ Sᶜ = 0 := mem_ae_iff.mp (show S ∈ ae μ from hSae)
    rwa [hCompl,add_zero,measure_univ] at h
  let a := (realTime p 1)⁻¹
  let b : {r : ℝ // 0 < r} := ⟨Real.exp 1,Real.exp_pos _⟩
  have ha (x : SliceQuotient p) : a • x = realDiagonalAction p b x := by
    have he : a = ((diag2 b.val b.property.ne',1) : Ambient p) := by
      apply Prod.ext
      · simp [a,realTime,b,diag2_inv]
      · simp [a,realTime]
    exact congrArg (· • x) he
  have hSa : MapsTo (fun x => a • x) S S := by
    intro x hx
    change a • x ∈ S
    rw [ha]
    exact hInv b hx
  have hMeasA : Measurable (fun x : SliceQuotient p => a • x) :=
    (continuous_const_smul a).measurable
  have hPresA : MeasurePreserving (fun x : SliceQuotient p => a • x) μ μ := by
    rw [funext ha]
    exact realDiagonalInvariant_of_coneInvariant p ν hCone b
  let j : S → SliceQuotient p := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hSm
  let νS : ProbabilityMeasure S := ⟨μ.comap j,⟨by
    rw [hj.comap_apply μ univ,image_univ]
    simpa only [j,Subtype.range_coe] using hMassS⟩⟩
  have hmap : (νS : Measure S).map j = μ := by
    rw [show (νS : Measure S) = μ.comap j from rfl,hj.map_comap]
    rw [show range j = S from Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hSae
  have hmapP : νS.map hj.measurable.aemeasurable = ν :=
    ProbabilityMeasure.toMeasure_injective hmap
  let f : C(S,S) :=
    ⟨fun x => ⟨a • x.val,hSa x.property⟩,
      ((continuous_const_smul a).comp continuous_subtype_val).subtype_mk _⟩
  have hSemi : Semiconj j f (fun x => a • x) := fun _ => rfl
  have hf : MeasurePreserving f (νS : Measure S) νS :=
    measurePreserving_of_embedding_map j hj f f.continuous.measurable _ hSemi νS (hmapP.symm ▸ hPresA)
  have hIter (n : ℕ) (x : S) : ((f^[n]) x).val = a^n • x.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_smul]
      change a • (((f^[n]) x).val) = _
      rw [ih]
  let : MetrizableSpace S := inferInstance
  let D : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hD : D.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace S) := rfl
  let P (x : SliceQuotient p) := HasHorocycleWindowsOn p A x ∧
    IsAtlasHorocycleLaw p μ A x (.dirac 0)
  have hLarge (τ : ℝ) (hτ : 0 < τ) : ∃ L : Set (SliceQuotient p), IsCompact L ∧
      (∀ x ∈ L, P x) ∧ (νS : Measure S) (Subtype.val ⁻¹' L)ᶜ < ENNReal.ofReal τ := by
    obtain ⟨B,hB,hBm,hB₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hDirac)
    let M := Bᶜ
    have hMm : MeasurableSet M := hBm.compl
    have hM : ∀ᵐ x ∂μ, x ∈ M := measure_eq_zero_iff_ae_notMem.1 hB₀
    obtain ⟨L,hLM,hLc,hDiff⟩ := hMm.exists_isCompact_sdiff_lt
      (μ := μ) (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hτ).ne'
    have hLL (x : SliceQuotient p) (hx : x ∈ L) : P x := by
      by_contra hn
      exact (hLM hx) (hB hn)
    refine ⟨L,hLc,hLL,?_⟩
    change (νS : Measure S) (j ⁻¹' Lᶜ) < ENNReal.ofReal τ
    rw [← Measure.map_apply hj.measurable hLc.isClosed.measurableSet.compl,hmap]
    have he : μ (M \ L) = μ Lᶜ := measure_inter_eq_of_ae hM
    rwa [← he]
  have hZero : measureEntropy f νS = 0 := by
    apply measureEntropy_eq_zero_of_compact_displacement_resets p hS D hD a f νS hf hIter P hLarge
    intro L hL hGood H V hH hV hVone
    obtain ⟨r,R,W,hr,hR,hRone,hW,hWone,hReset⟩ :=
      exists_transverse_rectangle_for_dirac_reset p μ A hL hGood hH hV hVone
    let U := relativeHorocycleTransverse p ⁻¹' (Metric.ball (0 : ℝ) r ×ˢ (R ×ˢ W))
    have hU : IsOpen U := (Metric.isOpen_ball.prod (hR.prod hW)).preimage
      (continuous_relativeHorocycleTransverse p)
    have hUone : (1 : Ambient p) ∈ U := by
      change relativeHorocycleTransverse p 1 ∈ Metric.ball (0 : ℝ) r ×ˢ (R ×ˢ W)
      have he : relativeHorocycleTransverse p 1 = (0,1,1) := by
        simp [relativeHorocycleTransverse]
      rw [he]
      exact ⟨Metric.mem_ball_self hr,hRone,hWone⟩
    refine ⟨U,hU,hUone,fun v hv n x hx hY hw => ?_⟩
    change relativeHorocycleTransverse p v ∈ Metric.ball (0 : ℝ) r ×ˢ (R ×ˢ W) at hv
    have hv₀ := hv.1
    change v.1 1 0 ∈ Metric.ball (0 : ℝ) r at hv₀
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hv₀
    obtain ⟨h₁,h₂,h₃⟩ := inverse_realTime_pow_preserves_transverse_rectangle p v hv₀ hv.2.1 hv.2.2 n
    exact hReset x hx _ hw hY h₁ h₂ h₃
  have hAmbientZero : measureEntropy (fun x : SliceQuotient p => a • x) ν = 0 := by
    rw [← hmapP,measureEntropy_map_eq_of_embedding νS j hj f _ hMeasA hSemi]
    exact hZero
  let : MeasurableConstSMul (Ambient p) (SliceQuotient p) :=
    ⟨fun g => (continuous_const_smul g).measurable⟩
  let e : SliceQuotient p ≃ᵐ SliceQuotient p := MeasurableEquiv.smul (realTime p 1)
  have hPres : MeasurePreserving e μ μ := by
    let c : {r : ℝ // 0 < r} := ⟨(Real.exp 1)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
    have h := realDiagonalInvariant_of_coneInvariant p ν hCone c
    change MeasurePreserving (fun x : SliceQuotient p =>
      ((diag2 c.val c.property.ne',1) : Ambient p) • x) μ μ at h
    change MeasurePreserving (fun x : SliceQuotient p => realTime p 1 • x) μ μ
    simpa only [c,realTime,Nat.cast_one] using h
  exact (measureEntropy_inverse_eq e ν hPres).symm.trans hAmbientZero

end Bugeaud

end

/- BugeaudRationalBallTests -/
section

/- Strict centred-ball tests may use a countable family of rational
radii without changing the set of points that pass the test. -/

namespace Bugeaud

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

theorem exists_rational_heavy_radius (μ ρ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (x R : ℝ) (level : ℝ≥0∞) (hlevel : level ≠ ∞)
    (h : ∃ r : ℝ, 0 < r ∧ r < R ∧ level * μ (closedBall x r) < ρ (closedBall x r)) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < R ∧
      level * μ (closedBall x (q : ℝ)) < ρ (closedBall x (q : ℝ)) := by
  obtain ⟨r,hr,hR,hheavy⟩ := h
  obtain ⟨q,hAnti,hqgt,hq⟩ := Real.exists_seq_rat_strictAnti_tendsto r
  let S (n : ℕ) := closedBall x (q n : ℝ)
  have hS : Antitone S := fun n m hnm => closedBall_subset_closedBall
    (by exact_mod_cast hAnti.antitone hnm)
  have hInter : (⋂ n, S n) = closedBall x r := by
    ext y
    simp only [Set.mem_iInter,S,mem_closedBall]
    exact ⟨fun hy => ge_of_tendsto' hq hy,fun hy n => hy.trans (hqgt n).le⟩
  have hFinite : μ (S 0) ≠ ∞ := (isCompact_closedBall _ _).measure_ne_top
  have hto := tendsto_measure_iInter_atTop (μ := μ) (fun n =>
    (isClosed_closedBall.measurableSet : MeasurableSet (S n)).nullMeasurableSet) hS ⟨0,hFinite⟩
  rw [hInter] at hto
  have hmult : Tendsto (fun n => level * μ (S n)) atTop (𝓝 (level * μ (closedBall x r))) :=
    (ENNReal.continuous_const_mul hlevel).continuousAt.tendsto.comp hto
  obtain ⟨n,hnR,hnHeavy⟩ := ((hq.eventually (Iio_mem_nhds hR)).and
    (hmult.eventually (Iio_mem_nhds hheavy))).exists
  exact ⟨q n,hr.trans (hqgt n),hnR,hnHeavy.trans_le (measure_mono (closedBall_subset_closedBall (hqgt n).le))⟩

def heavyLeafEvent {X : Type*} (laws restricted : X → Measure ℝ)
    (level : ℝ≥0∞) (R : ℝ) : Set X :=
  {x | ∃ r : ℝ, 0 < r ∧ r < R ∧
    level * laws x (closedBall 0 r) < restricted x (closedBall 0 r)}

theorem nullMeasurableSet_heavyLeafEvent {X : Type*} [MeasurableSpace X] (ξ : Measure X)
    (laws restricted : X → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (laws x)]
    (level : ℝ≥0∞) (hlevel : level ≠ ∞) (R : ℝ)
    (hL : ∀ q : ℚ, AEMeasurable (fun x => laws x (closedBall 0 (q : ℝ))) ξ)
    (hN : ∀ q : ℚ, AEMeasurable (fun x => restricted x (closedBall 0 (q : ℝ))) ξ) :
    NullMeasurableSet (heavyLeafEvent laws restricted level R) ξ := by
  let E (q : ℚ) : Set X := if (0 : ℝ) < q ∧ (q : ℝ) < R then
    {x | level * laws x (closedBall 0 (q : ℝ)) < restricted x (closedBall 0 (q : ℝ))} else ∅
  have hE (q : ℚ) : NullMeasurableSet (E q) ξ := by
    dsimp only [E]
    split_ifs
    · exact nullMeasurableSet_lt
        ((ENNReal.continuous_const_mul hlevel).measurable.comp_aemeasurable (hL q)) (hN q)
    · exact MeasurableSet.empty.nullMeasurableSet
  have he : heavyLeafEvent laws restricted level R = ⋃ q : ℚ, E q := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,hR,ht⟩ := exists_rational_heavy_radius (laws x) (restricted x) 0 R level hlevel hx
      refine Set.mem_iUnion.mpr ⟨q,?_⟩
      change x ∈ if (0 : ℝ) < q ∧ (q : ℝ) < R then _ else ∅
      rwa [if_pos ⟨hq,hR⟩]
    · intro hx
      obtain ⟨q,hxq⟩ := Set.mem_iUnion.mp hx
      dsimp only [E] at hxq
      split_ifs at hxq with hq
      · exact ⟨q,hq.1,hq.2,hxq⟩
      · exact hxq.elim
  rw [he]
  exact NullMeasurableSet.iUnion hE

end Bugeaud

end

/- BugeaudHeavyLeafCovariance -/
section

/- A projective dilation of leaf measures rescales the associated
maximal events, including the restriction to a moving orbit section. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory Metric Set
open scoped ENNReal

def leafSection {X : Type*} (τ : X × ℝ → X) (B : Set X) (x : X) : Set ℝ :=
  Prod.mk x ⁻¹' (τ ⁻¹' B)

theorem nullMeasurableSet_heavyLeafEvent_sections
    (p : ℕ) [Fact p.Prime] [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (law x)]
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    (τ : SliceQuotient p × ℝ → SliceQuotient p) (hτ : Measurable τ)
    {B : Set (SliceQuotient p)} (hB : MeasurableSet B)
    {level : ℝ≥0∞} (hlevel : level ≠ ∞) (R : ℝ) :
    NullMeasurableSet (heavyLeafEvent law (fun x => (law x).restrict (leafSection τ B x))
      level R) ν := by
  have hR (q : ℚ) : MeasurableSet (closedBall (0 : ℝ) (q : ℝ)) :=
    isClosed_closedBall.measurableSet
  apply nullMeasurableSet_heavyLeafEvent _ _ _ _ hlevel
  · intro q
    exact aemeasurable_atlasHorocycleLaw_apply p ν A hA law hGood (hR q)
  · intro q
    simp only [Measure.restrict_apply (hR q)]
    exact aemeasurable_atlasHorocycleLaw_apply_sections p ν A hA law hGood
      ((measurable_snd (hR q)).inter (hτ hB))

theorem preimage_heavyLeafEvent_dilation {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (law : X → Measure ℝ) (τ : X × ℝ → X)
    (F : X → X) {a : ℝ} (ha : 0 < a)
    (hComm : ∀ x t, τ (F x,a*t) = F (τ (x,t)))
    (hLaw : ∀ᵐ x ∂ν, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (F x) = d • (law x).map (fun r : ℝ => a*r))
    (B : Set X) (level : ℝ≥0∞) (R : ℝ) :
    F ⁻¹' heavyLeafEvent law (fun x => (law x).restrict (leafSection τ B x)) level R =ᵐ[ν]
      heavyLeafEvent law (fun x => (law x).restrict (leafSection τ (F ⁻¹' B) x)) level (R/a) := by
  filter_upwards [hLaw] with x hx
  obtain ⟨d,hd,hdf,hx⟩ := hx
  let e := (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv
  have hS (r : ℝ) : e ⁻¹' closedBall 0 (a*r) = closedBall 0 r := by
    ext t
    change (a*t ∈ closedBall 0 (a*r)) ↔ t ∈ closedBall 0 r
    simp only [mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos ha]
    exact mul_le_mul_iff_right₀ ha
  have hSe : e ⁻¹' leafSection τ B (F x) = leafSection τ (F ⁻¹' B) x := by
    ext t
    change τ (F x,a*t) ∈ B ↔ F (τ (x,t)) ∈ B
    rw [hComm]
  have hTest (r : ℝ) :
      (level * law (F x) (closedBall 0 (a*r)) <
          ((law (F x)).restrict (leafSection τ B (F x))) (closedBall 0 (a*r))) ↔
        (level * law x (closedBall 0 r) <
          ((law x).restrict (leafSection τ (F ⁻¹' B) x)) (closedBall 0 r)) := by
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet,hx,
      Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    change level * (d * (law x).map e (closedBall 0 (a*r))) <
        d * (law x).map e (closedBall 0 (a*r) ∩ leafSection τ B (F x)) ↔ _
    rw [e.measurableEmbedding.map_apply,e.measurableEmbedding.map_apply,
      preimage_inter,hS,hSe,← mul_left_comm d level]
    exact ENNReal.mul_lt_mul_iff_right hd.ne' hdf
  apply propext
  change (∃ r : ℝ, 0 < r ∧ r < R ∧ _) ↔ (∃ r : ℝ, 0 < r ∧ r < R/a ∧ _)
  constructor
  · rintro ⟨s,hs,hRs,hTestS⟩
    refine ⟨s/a,div_pos hs ha,(div_lt_div_iff_of_pos_right ha).2 hRs,(hTest (s/a)).1 ?_⟩
    have hEq : a*(s/a) = s := by field_simp
    rwa [hEq]
  · rintro ⟨s,hs,hRs,hTestS⟩
    exact ⟨a*s,mul_pos ha hs,by rw [mul_comm]; exact (lt_div_iff₀ ha).1 hRs,(hTest s).2 hTestS⟩

end Bugeaud

end

/- BugeaudMaximalBallEstimate -/
section

/- The fibrewise weak maximal estimate used in Lindenstrauss's
horocycle argument. The longitudinal measure need not be invariant. -/

namespace Bugeaud

open Filter Function MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal

theorem measure_le_of_heavy_centered_balls
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X] :
    ∃ C : ℕ, ∀ (μ ρ : Measure X) (A : Set X) (R : ℝ) (level : ℝ≥0∞),
      (∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ level * μ (closedBall x r) ≤ ρ (closedBall x r)) →
      level * μ A ≤ (C : ℝ≥0∞) * ρ univ := by
  classical
  obtain ⟨C,τ,hτ,hC⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  refine ⟨C,fun μ ρ A R level hHeavy => ?_⟩
  have hr (x : A) := hHeavy x.val x.property
  choose r hrpos hrR hrHeavy using hr
  let q : Besicovitch.BallPackage A X := ⟨Subtype.val,r,hrpos,R,hrR⟩
  obtain ⟨S,hdis,hcover⟩ := Besicovitch.exist_disjoint_covering_families hτ hC q
  let D (x : A) := closedBall (x : X) (r x)
  let U (i : Fin C) := ⋃ x : S i, D x.val
  have hcount (i : Fin C) : (S i).Countable :=
    (hdis i).countable_of_nonempty_interior fun x _ =>
      (nonempty_ball.2 (hrpos x)).mono ball_subset_interior_closedBall
  have hcover' : A ⊆ ⋃ i, U i := by
    intro x hx
    have h := hcover ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨i,x₀,hx₀,hm⟩ := mem_iUnion.mp h |>.imp fun _ h => mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨x₀,hx₀⟩,ball_subset_closedBall hm⟩⟩
  have hone (i : Fin C) : level * μ (U i) ≤ ρ univ := by
    let : Countable (S i) := (hcount i).to_subtype
    have hpair : Pairwise (Disjoint on (fun j : S i => D j.val)) := by
      intro a b hab
      exact hdis i a.property b.property (fun h => hab (Subtype.ext h))
    calc
      level * μ (U i) ≤ level * ∑' x : S i, μ (D x.val) :=
        by gcongr; exact measure_iUnion_le _
      _ = ∑' x : S i, level * μ (D x.val) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' x : S i, ρ (D x.val) := ENNReal.tsum_le_tsum fun x => hrHeavy x.val
      _ = ρ (U i) := (measure_iUnion hpair fun _ => isClosed_closedBall.measurableSet).symm
      _ ≤ ρ univ := measure_mono (subset_univ _)
  calc
    level * μ A ≤ level * μ (⋃ i, U i) := by gcongr
    _ ≤ level * ∑' i : Fin C, μ (U i) := by gcongr; exact measure_iUnion_le _
    _ = ∑' i : Fin C, level * μ (U i) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' _i : Fin C, ρ univ := ENNReal.tsum_le_tsum hone
    _ = (C : ℝ≥0∞) * ρ univ := by
      rw [tsum_fintype]
      simp [Finset.sum_const,nsmul_eq_mul]

/-- Integrating the centred-ball estimate over a transverse family
preserves the same constant. This is the last disintegration step of
the maximal estimate when the relevant balls lie in their plaques. -/
theorem integral_measure_le_of_heavy_centered_balls
    {T X : Type*} [MeasurableSpace T] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X] :
    ∃ C : ℕ, ∀ (ξ : Measure T) (μ ρ : T → Measure X) (A : T → Set X) (R : ℝ) (level : ℝ≥0∞),
      Measurable (fun u => μ u (A u)) → Measurable (fun u => ρ u univ) →
      (∀ᵐ u ∂ξ, ∀ x ∈ A u, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
        level * μ u (closedBall x r) ≤ ρ u (closedBall x r)) →
      level * (∫⁻ u, μ u (A u) ∂ξ) ≤ (C : ℝ≥0∞) * ∫⁻ u, ρ u univ ∂ξ := by
  obtain ⟨C,hC⟩ := measure_le_of_heavy_centered_balls (X := X)
  refine ⟨C,fun ξ μ ρ A R level hμ hρ hballs => ?_⟩
  rw [← lintegral_const_mul level hμ,← lintegral_const_mul _ hρ]
  exact lintegral_mono_ae (hballs.mono fun u h => hC (μ u) (ρ u) (A u) R level h)

/-- A weak maximal bound inside a disintegrated flow box. Only the
conditional probabilities on the plaques enter the ball inequality. -/
theorem compProd_measure_le_of_heavy_centered_balls
    {T X : Type*} [MeasurableSpace T] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X] :
    ∃ C : ℕ, ∀ (ξ : Measure T) [SFinite ξ] (κ : Kernel T X) [IsSFiniteKernel κ]
      (A B : Set (T × X)) (_hA : MeasurableSet A) (_hB : MeasurableSet B) (R : ℝ) (level : ℝ≥0∞),
      (∀ᵐ u ∂ξ, ∀ x, (u,x) ∈ A → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
        level * κ u (closedBall x r) ≤ κ u (closedBall x r ∩ Prod.mk u ⁻¹' B)) →
      level * (ξ ⊗ₘ κ) A ≤ (C : ℝ≥0∞) * (ξ ⊗ₘ κ) B := by
  obtain ⟨C,hC⟩ := integral_measure_le_of_heavy_centered_balls (T := T) (X := X)
  refine ⟨C,fun ξ _ κ _ A B hA hB R level hballs => ?_⟩
  let A₀ (u : T) := Prod.mk u ⁻¹' A
  let B₀ (u : T) := Prod.mk u ⁻¹' B
  let ρ (u : T) := (κ u).restrict (B₀ u)
  have hρ (u : T) : ρ u univ = κ u (B₀ u) := Measure.restrict_apply_univ _
  have hMeasA : Measurable (fun u => κ u (A₀ u)) := Kernel.measurable_kernel_prodMk_left hA
  have hMeasB : Measurable (fun u => ρ u univ) := by
    simp only [hρ]
    exact Kernel.measurable_kernel_prodMk_left hB
  have hheavy : ∀ᵐ u ∂ξ, ∀ x ∈ A₀ u, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      level * κ u (closedBall x r) ≤ ρ u (closedBall x r) := by
    filter_upwards [hballs] with u hu x hx
    obtain ⟨r,hr,hR,hlev⟩ := hu x hx
    refine ⟨r,hr,hR,?_⟩
    change level * κ u (closedBall x r) ≤ (κ u).restrict (B₀ u) (closedBall x r)
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hlev
  rw [Measure.compProd_apply hA,Measure.compProd_apply hB]
  simpa only [hρ] using hC ξ (fun u => κ u) ρ A₀ R level hMeasA hMeasB hheavy

/-- The same estimate applies when the ball test holds almost everywhere
on the product measure and the event is measurable up to a null set. -/
theorem compProd_measure_le_of_ae_heavy_centered_balls
    {T X : Type*} [MeasurableSpace T] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X] :
    ∃ C : ℕ, ∀ (ξ : Measure T) [SFinite ξ] (κ : Kernel T X) [IsSFiniteKernel κ]
      (A B : Set (T × X)) (_hA : NullMeasurableSet A (ξ ⊗ₘ κ)) (_hB : MeasurableSet B)
      (R : ℝ) (level : ℝ≥0∞),
      (∀ᵐ q ∂(ξ ⊗ₘ κ), q ∈ A → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
        level * κ q.1 (closedBall q.2 r) ≤ κ q.1 (closedBall q.2 r ∩ Prod.mk q.1 ⁻¹' B)) →
      level * (ξ ⊗ₘ κ) A ≤ (C : ℝ≥0∞) * (ξ ⊗ₘ κ) B := by
  obtain ⟨C,hC⟩ := compProd_measure_le_of_heavy_centered_balls (T := T) (X := X)
  refine ⟨C,fun ξ _ κ _ A B hA hB R level hballs => ?_⟩
  obtain ⟨A₀,hsub,hA₀,hEq₀⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨N,hN,hNm,hNull⟩ := exists_measurable_superset_of_null (ae_iff.1 hballs)
  let D := A₀ \ N
  have hD : MeasurableSet D := hA₀.diff hNm
  have hEq : D =ᵐ[ξ ⊗ₘ κ] A := by
    filter_upwards [hEq₀,measure_eq_zero_iff_ae_notMem.1 hNull] with q hq hqn
    change (q ∈ A₀) = (q ∈ A) at hq
    change (q ∈ A₀ ∧ q ∉ N) = (q ∈ A)
    rw [hq]
    exact propext (and_iff_left hqn)
  rw [← measure_congr hEq]
  apply hC ξ κ D B hD hB R level
  filter_upwards [] with u x hx
  by_contra hn
  exact hx.2 (hN (fun h => hn (h (hsub hx.1))))

end Bugeaud

end

/- BugeaudHorocycleLocalMaximal -/
section

/- The weak maximal inequality on a flow box, measured by the
arithmetic probability and the globally normalized leaf measures. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Metric ProbabilityTheory Set Topology
open scoped ENNReal ProbabilityTheory

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

noncomputable abbrev horocycleAction : SliceQuotient p × ℝ → SliceQuotient p :=
  fun q => upperUnipotent p q.2 • q.1

theorem exists_horocycleLocalMaximal_constant :
    ∃ C : ℕ, ∀ (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
      (A : Set (ArithmeticHorocycleFlowbox p)) (_hA : A.Countable)
      (law : SliceQuotient p → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (law x)]
      (_hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
      (B : ArithmeticHorocycleFlowbox p) (_hB : B ∈ A)
      (V D : Set (SliceQuotient p)) (_hV : MeasurableSet V) (_hD : MeasurableSet D)
      (R : ℝ) (level : ℝ≥0∞) (_hlevel : level ≠ ∞)
      (_hVfit : ∀ x ∈ V, ∃ q : B.domain p, B.chart p q = x ∧ windowFits p B q R),
        level * ν ((heavyLeafEvent law (fun x =>
          (law x).restrict (leafSection (horocycleAction p) D x)) level R) ∩ V) ≤
            (C : ℝ≥0∞) * ν (D ∩ range (B.chart p)) := by
  obtain ⟨C,hC⟩ := compProd_measure_le_of_ae_heavy_centered_balls
    (T := ArithmeticHorocycleTransverse p) (X := ℝ)
  refine ⟨C,fun ν _ A hA law _ hGood B hB V D hV hD R level hlevel hVfit => ?_⟩
  let φ := arithmeticHorocycleChart p B.center
  have hφ : Measurable φ := (continuous_arithmeticHorocycleChart p B.center).measurable
  let μ := arithmeticFlowboxMeasure p ν B.center B.transverse B.longitudinal
  let ξ := μ.map Prod.fst
  let κ := horizontalLeafKernel μ
  have hDis : ξ ⊗ₘ κ = μ := horizontalLeafKernel_disintegrates μ
  let U := range (B.chart p)
  have hUm : MeasurableSet U := B.isOpenEmbedding.isOpen_range.measurableSet
  have hPush : μ.map φ = ν.restrict U :=
    arithmeticFlowboxMeasure_push p ν B.center B.transverse B.longitudinal B.isOpenEmbedding
  have hQ : QuasiMeasurePreserving φ μ ν :=
    ⟨hφ,hPush ▸ Measure.absolutelyContinuous_restrict⟩
  let H := heavyLeafEvent law (fun x => (law x).restrict (leafSection (horocycleAction p) D x))
    level R
  have hH : NullMeasurableSet H ν :=
    nullMeasurableSet_heavyLeafEvent_sections p ν A hA law hGood (horocycleAction p)
      (continuous_upperUnipotent_action p).measurable hD hlevel R
  have hHV : NullMeasurableSet (H ∩ V) ν := hH.inter hV.nullMeasurableSet
  have hSub : H ∩ V ⊆ U := fun x hx => by
    obtain ⟨q,hq,_⟩ := hVfit x hx.2
    exact ⟨q,hq⟩
  have hEvalH : μ (φ ⁻¹' (H ∩ V)) = ν (H ∩ V) := by
    have h := hHV.mono_ac (show μ.map φ ≪ ν from hQ.absolutelyContinuous)
    rw [← Measure.map_apply₀ hφ.aemeasurable h,hPush,Measure.restrict_apply' hUm,
      inter_eq_left.mpr hSub]
  have hEvalD : μ (φ ⁻¹' D) = ν (D ∩ U) := by
    rw [← Measure.map_apply hφ hD,hPush,Measure.restrict_apply hD]
  rw [← hEvalH,← hEvalD,← hDis]
  apply hC ξ κ _ _ (hDis.symm ▸ hHV.preimage hQ) (hφ hD) R level
  rw [hDis]
  have hDom : ∀ᵐ q ∂μ, q ∈ B.domain p := by
    change ∀ᵐ q ∂((ν.comap (B.chart p)).map Subtype.val), q ∈ B.domain p
    exact (ae_map_iff measurable_subtype_coe.aemeasurable (B.domain_open p).measurableSet).2
      (Eventually.of_forall Subtype.property)
  have hAgree := ae_atlasHorocycleLaw_agrees_on_box p ν A hA law hGood
  filter_upwards [hDom,hQ.tendsto_ae.eventually hAgree] with q hq hAgreeq hqH
  obtain ⟨q',heq,hFit⟩ := hVfit (φ q) hqH.2
  let y : B.domain p := ⟨q,hq⟩
  have he : B.chart p y = φ q := rfl
  have hy : q' = y := B.isOpenEmbedding.injective (heq.trans he.symm)
  obtain ⟨c,hc,hcf,hLaw⟩ := hAgreeq B hB y he R (hy ▸ hFit)
  obtain ⟨r,hr,hR,hTest⟩ := hqH.1
  let S := closedBall (0 : ℝ) r
  let W := leafSection (horocycleAction p) D (φ q)
  let I := Ioo (-R) R
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hW : MeasurableSet W := measurable_prodMk_left
    ((continuous_upperUnipotent_action p).measurable hD)
  have hSI : S ⊆ I := by
    intro t ht
    change |t - 0| ≤ r at ht
    have hb := abs_lt.mp ((by simpa only [sub_zero] using ht : |t| ≤ r).trans_lt hR)
    exact ⟨hb.1,hb.2⟩
  let η := localHorocycleLaw p ν B y
  let lawq := law (φ q)
  have hProj (E : Set ℝ) (hE : MeasurableSet E) (hEI : E ⊆ I) : lawq E = c * η E := by
    have h := congrArg (fun m : Measure ℝ => m E) hLaw
    change lawq.restrict I E = (c • η.restrict I) E at h
    rw [Measure.restrict_apply hE,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hE,
      inter_eq_left.mpr hEI] at h
    exact h
  change level * lawq S < lawq.restrict W S at hTest
  rw [Measure.restrict_apply hS,hProj S hS hSI,
    hProj (S ∩ W) (hS.inter hW) (inter_subset_left.trans hSI),← mul_left_comm c level,
    ENNReal.mul_lt_mul_iff_right hc.ne' hcf] at hTest
  have hMove : (fun t : ℝ => t-q.2) ⁻¹' S = closedBall q.2 r := by
    ext t
    simp only [mem_preimage,S,mem_closedBall,Real.dist_eq,sub_zero]
  have hMoveW : (fun t : ℝ => t-q.2) ⁻¹' W = Prod.mk q.1 ⁻¹' (φ ⁻¹' D) := by
    ext t
    change upperUnipotent p (t-q.2) • φ q ∈ D ↔ φ (q.1,t) ∈ D
    obtain ⟨u,s⟩ := q
    dsimp [φ]
    rw [arithmeticHorocycleChart_translate,add_sub_cancel]
  change level * ((κ q.1).map (fun t => t-q.2)) S <
    ((κ q.1).map (fun t => t-q.2)) (S ∩ W) at hTest
  have hShift : Measurable (fun t : ℝ => t-q.2) := measurable_id.sub_const _
  rw [Measure.map_apply hShift hS,Measure.map_apply hShift (hS.inter hW),
    preimage_inter,hMove,hMoveW] at hTest
  exact ⟨r,hr,hR.le,hTest.le⟩

end Bugeaud

end

/- BugeaudMaximalScale -/
section

/- A finite collection of local maximal bounds and one invariant
contracting chart change give the bound at every longitudinal scale. -/

namespace Bugeaud

open Filter Function MeasureTheory Set Finset
open scoped ENNReal Topology

theorem finite_cover_heavy_measure_bound {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (A B : Set X) (V U : ι → Set X) (hcover : A ⊆ ⋃ i, V i)
    (level C : ℝ≥0∞) (hlocal : ∀ i, level * μ (A ∩ V i) ≤ C * μ (B ∩ U i)) :
    level * μ A ≤ ((Fintype.card ι : ℝ≥0∞) * C) * μ B := by
  have hsub : A ⊆ ⋃ i, A ∩ V i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  calc
    level * μ A ≤ level * ∑ i, μ (A ∩ V i) := by
      gcongr
      exact (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ = ∑ i, level * μ (A ∩ V i) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : ι, C * μ B :=
      Finset.sum_le_sum fun i _ => (hlocal i).trans (by gcongr; exact Set.inter_subset_left)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

/-- A weak maximal estimate at one scale extends to every scale if a
measure-preserving map contracts the scale of the corresponding events. -/
theorem global_heavy_measure_bound_of_contracting_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {F : X → X} (hF : MeasurePreserving F μ μ)
    (H : Set X → ℝ → Set X) (hmono : ∀ B, Monotone (H B))
    (hH : ∀ B R, MeasurableSet B → NullMeasurableSet (H B R) μ)
    {a R₀ : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hR₀ : 0 < R₀)
    (hScale : ∀ B R, MeasurableSet B → F ⁻¹' H B R =ᵐ[μ] H (F ⁻¹' B) (a*R))
    (level C : ℝ≥0∞) (hLocal : ∀ B, MeasurableSet B → level * μ (H B R₀) ≤ C * μ B)
    (B : Set X) (hB : MeasurableSet B) :
    level * μ (⋃ n : ℕ, H B (n+1)) ≤ C * μ B := by
  let D (n : ℕ) := ((F^[n]) ⁻¹' B)
  have hmD (n : ℕ) : MeasurableSet (D n) := (hF.measurable.iterate n) hB
  have hmeasure (n : ℕ) : μ (D n) = μ B := (hF.iterate n).measure_preimage hB.nullMeasurableSet
  have hn (n : ℕ) (R : ℝ) : μ (H B R) = μ (H (D n) (a^n*R)) := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      rw [ih]
      have h := hF.measure_preimage (hH (D n) (a^n*R) (hmD n))
      rw [← h,measure_congr (hScale (D n) (a^n*R) (hmD n))]
      have hD : F ⁻¹' D n = D (n+1) := by
        change F ⁻¹' ((F^[n]) ⁻¹' B) = (F^[n+1]) ⁻¹' B
        rw [iterate_succ,← preimage_comp]
      rw [hD,pow_succ',mul_assoc]
  have hbound (R : ℝ) : level * μ (H B R) ≤ C * μ B := by
    have hlim : Tendsto (fun n : ℕ => a^n*R) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha₁).mul_const R
    obtain ⟨n,hnR⟩ := (hlim.eventually (Iio_mem_nhds hR₀)).exists
    rw [hn n R,← hmeasure n]
    refine _root_.le_trans ?_ (hLocal _ (hmD n))
    gcongr
    exact hmono _ (show a^n*R ≤ R₀ from hnR.le)
  have hm : Monotone (fun n : ℕ => H B (n+1)) := by
    intro n m hnm
    exact hmono B (by exact_mod_cast Nat.succ_le_succ hnm)
  rw [hm.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le fun n => hbound _

end Bugeaud

end

/- BugeaudHorocycleGlobalMaximal -/
section

/- Compact support turns the chartwise maximal estimate into one
constant at all scales for an expanding preserving normalizer. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]

theorem exists_finite_horocycle_cover {K : Set (SliceQuotient p)} (hK : IsCompact K) :
    ∃ (R : ℝ) (N : ℕ) (B : Fin N → ArithmeticHorocycleFlowbox p)
      (V : Fin N → Set (SliceQuotient p)),
      0 < R ∧ K ⊆ ⋃ j, V j ∧ ∀ j, IsOpen (V j) ∧
        ∀ x ∈ V j, ∃ q : (B j).domain p, (B j).chart p q = x ∧ windowFits p (B j) q R := by
  classical
  obtain ⟨r,hr,hWindow⟩ := exists_uniform_horocyclePlaqueWindow p hK
  have hBox (x : K) := hWindow x.val x.property
  choose g U I z t hU hI hz _ hRoom hChart hEmb using hBox
  let B (x : K) : ArithmeticHorocycleFlowbox p := ⟨g x,U x,I x,hU x,hI x,hEmb x⟩
  let J (x : K) := Ioo (t x - r/2) (t x + r/2)
  let V (x : K) := range (fun q : U x ×ˢ J x => arithmeticHorocycleChart p (g x) q.val)
  have hJI (x : K) : J x ⊆ I x := fun s hs => hRoom x ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hV (x : K) : IsOpen (V x) := by
    have hInc : U x ×ˢ J x ⊆ U x ×ˢ I x := fun q hq => ⟨hq.1,hJI x hq.2⟩
    exact ((hEmb x).comp (Topology.IsOpenEmbedding.inclusion hInc
      (((hU x).prod isOpen_Ioo).preimage continuous_subtype_val))).isOpen_range
  have hMem (x : K) : x.val ∈ V x :=
    ⟨⟨(z x,t x),hz x,by exact ⟨by dsimp [J]; linarith,by dsimp [J]; linarith⟩⟩,hChart x⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hMem ⟨x,hx⟩⟩)
  let e := Fintype.equivFin (↑F : Type _)
  let σ (j : Fin (Fintype.card (↑F : Type _))) : K := (e.symm j).val
  refine ⟨r/2,_,B ∘ σ,V ∘ σ,by positivity,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hxV⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion.mpr ⟨e ⟨i,hi⟩,by simpa only [comp_apply,σ,Equiv.symm_apply_apply] using hxV⟩
  · intro j
    refine ⟨hV _,fun x hx => ?_⟩
    obtain ⟨q,hq⟩ := hx
    refine ⟨⟨q.val,q.property.1,hJI _ q.property.2⟩,hq,?_⟩
    intro s hs
    have hqJ := q.property.2
    change q.val.2 ∈ Ioo (t (σ j)-r/2) (t (σ j)+r/2) at hqJ
    exact hRoom (σ j) ⟨by linarith [hqJ.1,hs.1],by linarith [hqJ.2,hs.2]⟩

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

theorem horocycleGlobalMaximal_of_finite_cover
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (law x)]
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    (F : SliceQuotient p → SliceQuotient p) (hF : MeasurePreserving F ν ν)
    {a : ℝ} (ha : 1 < a)
    (hComm : ∀ x t, horocycleAction p (F x,a*t) = F (horocycleAction p (x,t)))
    (hCov : ∀ᵐ x ∂ν, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (F x) = d • (law x).map (fun r : ℝ => a*r))
    {K : Set (SliceQuotient p)} (hK : ∀ᵐ x ∂ν, x ∈ K)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (B : Fin N → ArithmeticHorocycleFlowbox p)
    (V : Fin N → Set (SliceQuotient p)) (hB : ∀ j, B j ∈ A)
    (hV : ∀ j, IsOpen (V j)) (hCover : K ⊆ ⋃ j, V j)
    (hWindow : ∀ j x, x ∈ V j → ∃ q : (B j).domain p,
      (B j).chart p q = x ∧ windowFits p (B j) q R₀) :
    ∃ C : ℕ, ∀ {D : Set (SliceQuotient p)}, MeasurableSet D →
      ∀ level : ℝ≥0∞, level ≠ ∞ →
        level * ν (⋃ n : ℕ, heavyLeafEvent law (fun x => (law x).restrict
          (leafSection (horocycleAction p) D x)) level (n+1)) ≤ (C : ℝ≥0∞) * ν D := by
  obtain ⟨C,hC⟩ := exists_horocycleLocalMaximal_constant p
  refine ⟨N*C,fun {D} hD level hlevel => ?_⟩
  let H (D : Set (SliceQuotient p)) (R : ℝ) :=
    heavyLeafEvent law (fun x => (law x).restrict (leafSection (horocycleAction p) D x)) level R
  have hS (D : Set (SliceQuotient p)) (R : ℝ) (hDm : MeasurableSet D) :
      NullMeasurableSet (H D R) ν :=
    nullMeasurableSet_heavyLeafEvent_sections p ν A hA law hGood (horocycleAction p)
      (continuous_upperUnipotent_action p).measurable hDm hlevel R
  have hMono (D : Set (SliceQuotient p)) : Monotone (H D) := by
    intro r s hrs x hx
    obtain ⟨ρ,hρ,hr,hTest⟩ := hx
    exact ⟨ρ,hρ,hr.trans_le hrs,hTest⟩
  have hScale (D : Set (SliceQuotient p)) (R : ℝ) (_hD : MeasurableSet D) :
      F ⁻¹' H D R =ᵐ[ν] H (F ⁻¹' D) (a⁻¹*R) := by
    rw [mul_comm,← div_eq_mul_inv]
    exact preimage_heavyLeafEvent_dilation ν law (horocycleAction p) F
      (zero_lt_one.trans ha) hComm hCov D level R
  have hLocal (D : Set (SliceQuotient p)) (hD : MeasurableSet D) :
      level * ν (H D R₀) ≤ (↑(N*C) : ℝ≥0∞) * ν D := by
    rw [← measure_inter_eq_of_ae hK (s := H D R₀),inter_comm K]
    have hSub : H D R₀ ∩ K ⊆ ⋃ i, V i := inter_subset_right.trans hCover
    have hBounds (j : Fin N) : level * ν ((H D R₀ ∩ K) ∩ V j) ≤
        (C : ℝ≥0∞) * ν (D ∩ range ((B j).chart p)) := by
      calc
        _ ≤ level * ν (H D R₀ ∩ V j) := by
          gcongr
          exact inter_subset_left
        _ ≤ _ := hC ν A hA law hGood (B j) (hB j) (V j) D (hV j).measurableSet hD
          R₀ level hlevel (hWindow j)
    simpa only [Fintype.card_fin,Nat.cast_mul] using
      finite_cover_heavy_measure_bound ν (H D R₀ ∩ K) D V (fun j => range ((B j).chart p))
        hSub level (C : ℝ≥0∞) hBounds
  exact global_heavy_measure_bound_of_contracting_scale ν hF H hMono hS
    (inv_pos.mpr (zero_lt_one.trans ha)) (inv_lt_one_of_one_lt₀ ha) hR₀ hScale level _ hLocal D hD

end Bugeaud

end

/- BugeaudHorocycleFiniteEvent -/
section

/- Finiteness of the normalized global horocycle law is invariant
under each real diagonal and local-factor normalizer. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

/-- Every fixed measure-preserving normalizer acts projectively on the
given global law almost everywhere. Temporarily adjoining charts for
this normalizer preserves the original law by its uniqueness. -/
theorem ae_horocycleLaw_normalizer_covariance_of_any_atlas
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (law x))
    (a : ℝ) (ha : a ≠ 0) (b : SL(2,ℚ_[p]))
    (hPres : MeasurePreserving (fun x : SliceQuotient p => ((diag2 a ha,b) : Ambient p) • x)
      (ν : Measure (SliceQuotient p)) ν) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (((diag2 a ha,b) : Ambient p) • x) = d • (law x).map (fun r : ℝ => a^2*r) := by
  let μ : Measure (SliceQuotient p) := ν
  obtain ⟨A',law',_,hSub,hGood',hCov'⟩ :=
    exists_horocycleLaw_family_for_normalizers_including p ν hCone hK hνK hA
      (fun _ : Unit => ⟨a,ha⟩) (fun _ => b) (fun _ => hPres)
  have hAgree : law =ᵐ[μ] law' := by
    filter_upwards [hGood,hGood'] with x hx hx'
    have hRestrict : IsAtlasHorocycleLaw p μ A x (law' x) := by
      refine ⟨hx'.2.1,hx'.2.2.1,hx'.2.2.2.1,?_⟩
      intro n B hB q hq hFit
      exact hx'.2.2.2.2 n B (hSub hB) q hq hFit
    exact IsAtlasHorocycleLaw.unique p μ A x hx.1 hx.2 hRestrict
  have hAgreeF := hPres.quasiMeasurePreserving.tendsto_ae.eventually hAgree
  filter_upwards [hAgree,hAgreeF,hCov'] with x hx hFx hCov
  obtain ⟨d,hd₀,hd₁,hd⟩ := hCov ()
  refine ⟨d,hd₀,hd₁,?_⟩
  change law (((diag2 a ha,b) : Ambient p) • x) = law' (((diag2 a ha,b) : Ambient p) • x) at hFx
  exact hFx.trans (hd.trans (congrArg (fun m : Measure ℝ => d • m.map (fun r : ℝ => a^2*r)) hx.symm))

/-- On a jointly ergodic compact cone probability, the global
horocycle laws are either finite almost everywhere or infinite almost everywhere. -/
theorem ae_finite_or_ae_infinite_horocycleLaw_of_jointlyErgodic
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    (hJoint : IsJointlyErgodic (fullConeAction p) ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ)
    (hGood : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (law x)) :
    (∀ᵐ x ∂(ν : Measure (SliceQuotient p)), law x univ ≠ ∞) ∨
      (∀ᵐ x ∂(ν : Measure (SliceQuotient p)), law x univ = ∞) := by
  let μ : Measure (SliceQuotient p) := ν
  let B : Set (SliceQuotient p) := {x | law x univ ≠ ∞}
  have hB : NullMeasurableSet B μ := by
    have H := aemeasurable_atlasHorocycleLaw_apply p μ A hA law hGood MeasurableSet.univ
    exact H.nullMeasurableSet_preimage (measurableSet_singleton (∞ : ℝ≥0∞)).compl
  have hInv (c : ConeParameter) : fullConeAction p c ⁻¹' B =ᵐ[μ] B := by
    let a : ℝ := ((c.2 : ℝ) * (p : ℝ)^c.1)⁻¹
    have ha : a ≠ 0 :=
      inv_ne_zero (mul_ne_zero (zero_lt_one.trans_le c.2.property).ne'
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero)))
    let b := (coneTime p c.1 c.2 c.2.property).2
    have hCov := ae_horocycleLaw_normalizer_covariance_of_any_atlas p ν hCone hK hνK A hA law hGood
      a ha b (hCone c)
    filter_upwards [hCov] with x hx
    obtain ⟨d,hd₀,hd₁,hd⟩ := hx
    have H := congrArg (fun m : Measure ℝ => m univ) hd
    have hScale : Measurable (fun r : ℝ => a^2*r) := measurable_const.mul measurable_id
    change (law (fullConeAction p c x)) univ = (d • (law x).map (fun r : ℝ => a^2*r)) univ at H
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hScale MeasurableSet.univ,preimage_univ] at H
    change ((law (fullConeAction p c x)) univ ≠ ∞) = ((law x) univ ≠ ∞)
    rw [H]
    exact propext (not_congr (by simp [ENNReal.mul_eq_top,hd₀.ne',hd₁]))
  obtain ⟨D,_,hD,hDB⟩ := hB.exists_measurable_superset_ae_eq
  have hInvD (c : ConeParameter) : fullConeAction p c ⁻¹' D =ᵐ[μ] D := by
    have hPull : fullConeAction p c ⁻¹' D =ᵐ[μ] fullConeAction p c ⁻¹' B :=
      (hCone c).quasiMeasurePreserving.tendsto_ae.eventually hDB
    exact hPull.trans ((hInv c).trans hDB.symm)
  rcases hJoint D hD hInvD with hZero | hOne
  · right
    have hNull : μ B = 0 := (measure_congr hDB.symm).trans hZero
    have hNot : ∀ᵐ x ∂μ, x ∉ B := measure_eq_zero_iff_ae_notMem.mp hNull
    exact hNot.mono fun _ hx => not_not.mp hx
  · left
    have hNull : μ Dᶜ = 0 := by
      rw [measure_compl hD (measure_ne_top μ _),measure_univ,hOne,tsub_self]
    have hDae : ∀ᵐ x ∂μ, x ∈ D := mem_ae_iff.mpr hNull
    filter_upwards [hDae,hDB] with x hx hxe
    change x ∈ B
    exact hxe.mp hx

end Bugeaud

end

/- BugeaudConeMaximal -/
section

/- The cone-invariant arithmetic probability has one global horocycle
maximal constant. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

variable (p : ℕ) [Fact p.Prime]

theorem horocycleAction_diagonal_scales (a : ℝ) (ha : a ≠ 0)
    (x : SliceQuotient p) (t : ℝ) :
    horocycleAction p (((diag2 a ha,1) : Ambient p) • x,a^2*t) =
      ((diag2 a ha,1) : Ambient p) • horocycleAction p (x,t) := by
  let g : Ambient p := (diag2 a ha,1)
  change upperUnipotent p (a^2*t) • (g • x) = g • (upperUnipotent p t • x)
  rw [← mul_smul,← mul_smul]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change (transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one (a^2*t) * diag2 a ha).val =
      (diag2 a ha * transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t).val
    rw [coe_mul,coe_mul,diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals field_simp [ha]
  · rfl

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

theorem horocycleGlobalMaximal_of_cone_with_cover
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (law x)]
    (hGood : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (law x))
    {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (B : Fin N → ArithmeticHorocycleFlowbox p)
    (V : Fin N → Set (SliceQuotient p)) (hB : ∀ j, B j ∈ A)
    (hV : ∀ j, IsOpen (V j)) (hCover : K ⊆ ⋃ j, V j)
    (hWindow : ∀ j x, x ∈ V j → ∃ q : (B j).domain p,
      (B j).chart p q = x ∧ windowFits p (B j) q R₀) :
    ∃ C : ℕ, ∀ {D : Set (SliceQuotient p)}, MeasurableSet D →
      ∀ level : ℝ≥0∞, level ≠ ∞ →
        level * (ν : Measure (SliceQuotient p)) (⋃ n : ℕ, heavyLeafEvent law (fun x =>
          (law x).restrict (leafSection (horocycleAction p) D x)) level (n+1)) ≤
            (C : ℝ≥0∞) * (ν : Measure (SliceQuotient p)) D := by
  let : T2Space (SliceQuotient p) := sliceQuotient_t2Space p
  let μ : Measure (SliceQuotient p) := ν
  let a : {r : ℝ // 0 < r} := ⟨2,by norm_num⟩
  let F (x : SliceQuotient p) := ((diag2 a.val a.property.ne',1) : Ambient p) • x
  have hF : MeasurePreserving F μ μ :=
    realDiagonalInvariant_of_coneInvariant p ν hCone a
  have hCov := ae_horocycleLaw_normalizer_covariance_of_any_atlas p ν hCone hK hνK A hA law
    hGood a.val a.property.ne' 1 hF
  have hKae : ∀ᵐ x ∂μ, x ∈ K := by
    apply mem_ae_iff.mpr
    change μ Kᶜ = 0
    rw [measure_compl hK.isClosed.measurableSet (measure_ne_top μ _),measure_univ,hνK,tsub_self]
  exact horocycleGlobalMaximal_of_finite_cover p μ A hA law hGood F hF
    (show 1 < a.val^2 by norm_num [a]) (horocycleAction_diagonal_scales p a.val a.property.ne')
    hCov hKae hR₀ B V hB hV hCover hWindow

end Bugeaud

end

/- BugeaudDoublingScale -/
section

/- Projective diagonal covariance transfers doubling at unit radius
to the rounded shearing radius at a previous orbit time. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- The strict doubling comparison on the closed interval of radius
`r` with its inner interval of radius `ρ*r`. -/
def horocycleScaleDoubles (μ : Measure ℝ) (ρ r : ℝ) : Prop :=
  2 * μ (Icc (-(ρ*r)) (ρ*r)) < μ (Icc (-r) r)

/-- Projective dilation takes a doubling comparison at one radius to
the same comparison at the dilated radius. -/
theorem horocycleScaleDoubles_map_dilation
    (μ : Measure ℝ) {a : ℝ} (ha : 0 < a) {d : ℝ≥0∞} (hd₀ : d ≠ 0) (hd₁ : d ≠ ∞)
    (ρ r : ℝ) :
    horocycleScaleDoubles (d • μ.map (fun x : ℝ => a*x)) ρ (a*r) ↔
      horocycleScaleDoubles μ ρ r := by
  have hM : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  have hPre (s : ℝ) : (fun x : ℝ => a*x) ⁻¹' Icc (-(a*s)) (a*s) = Icc (-s) s := by
    ext t
    change (-(a*s) ≤ a*t ∧ a*t ≤ a*s) ↔ -s ≤ t ∧ t ≤ s
    rw [← mul_neg,mul_le_mul_iff_right₀ ha,mul_le_mul_iff_right₀ ha]
  have hMass (s : ℝ) :
      (d • μ.map (fun x : ℝ => a*x)) (Icc (-(a*s)) (a*s)) = d*μ (Icc (-s) s) := by
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hM measurableSet_Icc,hPre]
  unfold horocycleScaleDoubles
  rw [show ρ*(a*r) = a*(ρ*r) by ring,hMass,hMass,← mul_left_comm d 2]
  exact ENNReal.mul_lt_mul_iff_right hd₀ hd₁

variable (p : ℕ) [Fact p.Prime]

/-- Doubling at unit radius at time `n+k` implies doubling at
radius `exp(2k)` at time `n`, provided the projective law at the
intermediate point is in the common covariance set. -/
theorem horocycleScaleDoubles_of_later_unit_doubling
    (law : SliceQuotient p → Measure ℝ) (x : SliceQuotient p) (n k : ℕ) (ρ : ℝ)
    (hCov : ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ law (realTime p k • (realTime p n • x)) =
      d • (law (realTime p n • x)).map (fun r : ℝ => ((Real.exp k)⁻¹)^2*r))
    (hUnit : horocycleScaleDoubles (law (realTime p (n+k) • x)) ρ 1) :
    horocycleScaleDoubles (law (realTime p n • x)) ρ (Real.exp (2*(k : ℝ))) := by
  have hTime : realTime p k • (realTime p n • x) = realTime p (n+k) • x := by
    rw [← mul_smul,← realTime_one_pow p k,← realTime_one_pow p n,← pow_add,
      Nat.add_comm k n,realTime_one_pow]
  obtain ⟨d,hd₀,hd₁,hd⟩ := hCov
  rw [← hTime,hd] at hUnit
  let a := ((Real.exp k)⁻¹)^2
  have ha : 0 < a := pow_pos (inv_pos.mpr (Real.exp_pos _)) _
  have hr : a*Real.exp (2*(k : ℝ)) = 1 := by
    dsimp [a]
    rw [two_mul,Real.exp_add,← pow_two,← mul_pow,inv_mul_cancel₀ (Real.exp_ne_zero _),one_pow]
  rw [← hr] at hUnit
  exact (horocycleScaleDoubles_map_dilation (law (realTime p n • x)) ha hd₀.ne' hd₁ ρ
    (Real.exp (2*(k : ℝ)))).mp hUnit

/-- At an even intermediate time, the decreasing rounded shearing
radius is obtained by subtracting half that time from the integer leaf scale. -/
theorem decreasing_shearing_radius_eq_realTime_scale {m i : ℕ} (hi : i ≤ m) :
    Real.exp (2*((m-i : ℕ) : ℝ)) = Real.exp (-(2*(i : ℝ))) * Real.exp (2*(m : ℝ)) := by
  rw [Nat.cast_sub hi,← Real.exp_add]
  congr 1
  ring

end Bugeaud

end

/- BugeaudSynchronizedLeafChoices -/
section

/- A doubled leaf window with small exceptional mass for two base
points contains a common good parameter in its outer annulus. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

def allRadiusLeafGood {X : Type*} (law : X → Measure ℝ) (τ : X × ℝ → X)
    (L : Set X) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r →
    law x (closedBall 0 r ∩ leafSection τ Lᶜ x) ≤ (1/16 : ℝ≥0∞) * law x (closedBall 0 r)

theorem allRadiusLeafGood_compl_eq {X : Type*} (law : X → Measure ℝ) (τ : X × ℝ → X)
    (L : Set X) :
    {x | allRadiusLeafGood law τ L x}ᶜ = ⋃ n : ℕ,
      heavyLeafEvent law (fun x => (law x).restrict (leafSection τ Lᶜ x)) (1/16) (n+1) := by
  ext x
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_iUnion,allRadiusLeafGood]
  push Not
  constructor
  · rintro ⟨r,hr,hTest⟩
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨n,r,hr,hn.trans (by linarith),?_⟩
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hTest
  · rintro ⟨n,r,hr,_,hTest⟩
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet] at hTest
    exact ⟨r,hr,hTest⟩

theorem horocycleAllRadiusGood_large
    (p : ℕ) [Fact p.Prime] [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]
    (ν : Measure (SliceQuotient p)) [IsFiniteMeasure ν]
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (law x)]
    (hGood : ∀ᵐ x ∂ν, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p ν A x (law x))
    (C : ℕ)
    (hMax : ∀ {D : Set (SliceQuotient p)}, MeasurableSet D →
      ∀ level : ℝ≥0∞, level ≠ ∞ →
        level * ν (⋃ n : ℕ, heavyLeafEvent law (fun x => (law x).restrict
          (leafSection (horocycleAction p) D x)) level (n+1)) ≤ (C : ℝ≥0∞) * ν D)
    {L : Set (SliceQuotient p)} (hL : MeasurableSet L) :
    let G := {x | allRadiusLeafGood law (horocycleAction p) L x}
    NullMeasurableSet G ν ∧ ν Gᶜ ≤ (16 : ℝ≥0∞) * (C : ℝ≥0∞) * ν Lᶜ := by
  let G := {x | allRadiusLeafGood law (horocycleAction p) L x}
  have hEq := allRadiusLeafGood_compl_eq law (horocycleAction p) L
  have hc : (1/16 : ℝ≥0∞) ≠ ∞ := by
    norm_num
  have hm : NullMeasurableSet Gᶜ ν := by
    rw [hEq]
    exact NullMeasurableSet.iUnion fun n =>
      nullMeasurableSet_heavyLeafEvent_sections p ν A hA law hGood (horocycleAction p)
        (continuous_upperUnipotent_action p).measurable hL.compl hc (n+1)
  refine ⟨by simpa only [compl_compl] using hm.compl,?_⟩
  have h := hMax hL.compl (1/16) hc
  rw [← hEq] at h
  change ν Gᶜ ≤ (16 : ℝ≥0∞) * (C : ℝ≥0∞) * ν Lᶜ
  have hId : (16 : ℝ≥0∞) * (1/16) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    ν Gᶜ = 16 * ((1/16) * ν Gᶜ) := by rw [← mul_assoc,hId,one_mul]
    _ ≤ _ := by rw [mul_assoc]; gcongr

theorem exists_synchronized_horocycle_annulus_parameter {X : Type*}
    (law : X → Measure ℝ) (τ : X × ℝ → X) (L : Set X)
    (x y : X) [IsFiniteMeasureOnCompacts (law x)] (heq : law x = law y)
    (hx : allRadiusLeafGood law τ L x) (hy : allRadiusLeafGood law τ L y)
    {ρ r : ℝ} (hr : 0 < r)
    (hDouble : horocycleScaleDoubles (law x) ρ r) :
    ∃ t : ℝ, ρ*r < |t| ∧ |t| ≤ r ∧ τ (x,t) ∈ L ∧ τ (y,t) ∈ L := by
  let μ := law x
  let S := closedBall (0 : ℝ) r
  let I := closedBall (0 : ℝ) (ρ*r)
  let X₁ := S ∩ leafSection τ Lᶜ x
  let X₂ := S ∩ leafSection τ Lᶜ y
  have hBall (s : ℝ) : closedBall (0 : ℝ) s = Icc (-s) s := by
    ext t
    simp only [mem_closedBall,Real.dist_eq,sub_zero,abs_le,mem_Icc]
  have hD : 2 * μ I < μ S := by simpa only [μ,S,I,hBall,horocycleScaleDoubles] using hDouble
  have hμS : μ S ≠ ∞ := (isCompact_closedBall _ _).measure_ne_top
  have hμI : μ I ≠ ∞ := (isCompact_closedBall _ _).measure_ne_top
  have hμ₁ : μ X₁ ≠ ∞ := ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hμS)).ne
  have hμ₂ : μ X₂ ≠ ∞ := ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hμS)).ne
  have hu₁ : μ X₁ ≤ (1/16 : ℝ≥0∞)*μ S := hx r hr
  have hu₂ : μ X₂ ≤ (1/16 : ℝ≥0∞)*μ S := by rw [show μ = law y from heq]; exact hy r hr
  by_contra hNo
  have hSub : S ⊆ I ∪ (X₁ ∪ X₂) := by
    intro t ht
    by_cases hi : t ∈ I
    · exact Or.inl hi
    · right
      have htr : |t| ≤ r := by simpa [S,mem_closedBall,Real.dist_eq] using ht
      have hti : ρ*r < |t| := by
        by_contra hn
        exact hi (by simpa [I,mem_closedBall,Real.dist_eq] using le_of_not_gt hn)
      by_cases htx : τ (x,t) ∈ L
      · right
        exact ⟨ht,fun hty => hNo ⟨t,hti,htr,htx,hty⟩⟩
      · exact Or.inl ⟨ht,htx⟩
  have hSum : μ S ≤ μ I + μ X₁ + μ X₂ :=
    (measure_mono hSub).trans ((measure_union_le _ _).trans (by
      rw [add_assoc]
      gcongr
      exact measure_union_le _ _))
  have hD' := ENNReal.toReal_strict_mono hμS hD
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hμS) hu₁
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hμS) hu₂
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hμI,hμ₁⟩,hμ₂⟩) hSum
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hμI,hμ₁⟩) hμ₂,
    ENNReal.toReal_add hμI hμ₁] at hReal
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at hD' h₁ h₂
  linarith [ENNReal.toReal_nonneg (a := μ I)]

end Bugeaud

end

/- BugeaudRoundedShearing -/
section

/- Rounded logarithmic scales for polynomial shearing on the time-one grid. -/

namespace Bugeaud

/-- Every sufficiently large positive ratio has a bracketing pair
of consecutive even exponential scales. -/
theorem exists_even_exp_scale_bracket
    {z θ : ℝ} (hz : 0 < z) (hθ : 0 < θ) (N : ℕ)
    (hN : Real.exp (2*(N : ℝ))*z ≤ θ) :
    ∃ m : ℕ, N ≤ m ∧ Real.exp (2*(m : ℝ))*z ≤ θ ∧ θ < Real.exp (2*((m+1 : ℕ) : ℝ))*z := by
  let t := Real.log (θ/z)/2
  have hRatio : 0 < θ/z := div_pos hθ hz
  have hLog : (2*(N : ℝ)) ≤ Real.log (θ/z) := by
    have h := Real.log_le_log (Real.exp_pos (2*(N : ℝ))) ((le_div_iff₀ hz).2 hN)
    rwa [Real.log_exp] at h
  have hNat : (N : ℝ) ≤ t := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (by simpa only [mul_comm] using hLog)
  let m := ⌊t⌋₊
  have ht : 0 ≤ t := (Nat.cast_nonneg N).trans hNat
  have hLower : (m : ℝ) ≤ t := Nat.floor_le ht
  have hUpper : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  refine ⟨m,Nat.le_floor hNat,?_,?_⟩
  · have hLogLower : 2*(m : ℝ) ≤ Real.log (θ/z) := by dsimp [t] at hLower; linarith
    have H := Real.exp_le_exp.mpr hLogLower
    rw [Real.exp_log hRatio] at H
    exact (le_div_iff₀ hz).1 H
  · have hLogUpper : Real.log (θ/z) < 2*((m+1 : ℕ) : ℝ) := by
      rw [Nat.cast_succ]
      dsimp [t] at hUpper
      linarith
    have H := Real.exp_lt_exp.mpr hLogUpper
    rw [Real.exp_log hRatio] at H
    exact (div_lt_iff₀ hz).1 H

private theorem exp_even_succ (m : ℕ) :
    Real.exp (2*((m+1 : ℕ) : ℝ)) = Real.exp 2 * Real.exp (2*(m : ℝ)) := by
  rw [Nat.cast_succ,← Real.exp_add]
  congr 1
  ring

private theorem exp_twenty_le_of_linear_time {m n : ℕ} (ht : (n : ℝ) < (m : ℝ)/100) :
    Real.exp (20*(n : ℝ)) ≤ Real.exp (2*(m : ℝ)) := Real.exp_le_exp.mpr (by
  have h : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith)

private theorem exp_nat_adapted {x : ℝ} (j : ℕ) : (Real.exp x)^j = Real.exp (j*x) := by
  rw [Real.exp_nat_mul]

private theorem abs_divergence_bound (b d q : ℝ) : |b+d-q| ≤ |b| + |d| + |q| := by
  have H := abs_add_le (b+d) (-q)
  rw [abs_neg] at H
  exact H.trans (add_le_add_left (abs_add_le b d) _)

private theorem abs_linear_le_divergence_add (b d q : ℝ) :
    |d| ≤ |b+d-q| + (|b| + |q|) := by
  have he : d = (b+d-q) + (q + (-b)) := by ring
  calc
    |d| ≤ |b+d-q| + |q+(-b)| := by
      conv_lhs => rw [he]
      exact abs_add_le (b+d-q) (q + (-b))
    _ ≤ _ := by
      have h := abs_add_le q (-b)
      rw [abs_neg,add_comm |q| |b|] at h
      exact add_le_add_right h _

private theorem abs_quadratic_le_divergence_add (b d q : ℝ) :
    |q| ≤ |b+d-q| + (|b| + |d|) := by
  have he : q = -(b+d-q) + (b+d) := by ring
  calc
    |q| ≤ |-(b+d-q)| + |b+d| := by
      conv_lhs => rw [he]
      exact abs_add_le (-(b+d-q)) (b+d)
    _ ≤ _ := by rw [abs_neg]; exact add_le_add_right (abs_add_le b d) _

/-- The polynomial divergence and drift estimates on a rounded annulus. -/
def RoundedShearingBounds (ρ b d c : ℝ) (n : ℕ) (R : ℝ) : Prop :=
  let C := 4 * Real.exp 2 / ρ
  let η := max |d| (Real.sqrt |c|)
  let c' := Real.exp (2*(n : ℝ))*c
  0 < R ∧ |c'| ≤ C*η ∧ ∀ t : ℝ, ρ*R ≤ |t| → |t| ≤ R →
    ρ^2/(16*Real.exp 2) ≤ |Real.exp (-(2*(n : ℝ)))*b+d*t-c'*t^2| ∧
      |Real.exp (-(2*(n : ℝ)))*b+d*t-c'*t^2| ≤ 1+C+C^2 ∧
      |c'*t| ≤ C * Real.sqrt (C*η)

private theorem roundedShearingBounds_of_coefficient_control
    {ρ b d c R : ℝ} {n : ℕ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hb : |b| ≤ ρ^2/(16*Real.exp 2)) (hR : 0 < R)
    (hce : (Real.sqrt |c| * Real.exp (n : ℝ))^2 ≤
      (4 * Real.exp 2 / ρ) * max |d| (Real.sqrt |c|))
    (hshape : (Real.sqrt |c| * Real.exp (n : ℝ) ≤ |d| ∧
          ρ / (4*Real.exp 2) ≤ |d| * R ∧ |d| * R ≤ ρ/4) ∨
        (|d| ≤ Real.sqrt |c| * Real.exp (n : ℝ) ∧
          4/ρ ≤ (Real.sqrt |c| * Real.exp (n : ℝ))*R ∧
          (Real.sqrt |c| * Real.exp (n : ℝ))*R ≤ 4*Real.exp 2/ρ)) :
    RoundedShearingBounds ρ b d c n R := by
  let C := 4*Real.exp 2/ρ
  let η := max |d| (Real.sqrt |c|)
  let a := Real.sqrt |c| * Real.exp (n : ℝ)
  let c' := Real.exp (2*(n : ℝ))*c
  let b' := Real.exp (-(2*(n : ℝ)))*b
  let θ := ρ^2/(16*Real.exp 2)
  have hExp : 1 ≤ Real.exp (2 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
  have hC : 4 ≤ C := (le_div_iff₀ hρ).mpr (by linarith)
  have hθ : θ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    have hSq : ρ^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hρ.le hρ₁.le 2
    linarith)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hB : |b'| ≤ θ := by
    dsimp [b']
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans hb
  have hc' : |c'| = a^2 := by
    dsimp [c',a]
    rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_pow,Real.sq_sqrt (abs_nonneg _),mul_comm]
    rw [two_mul,Real.exp_add,pow_two]
  refine ⟨hR,hc'.trans_le hce,fun t ht₀ ht₁ => ?_⟩
  let D := |d| * |t|
  let V := a*|t|
  have hD₀ : 0 ≤ D := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hV₀ : 0 ≤ V := mul_nonneg ha (abs_nonneg _)
  have hLinear : |d*t| = D := abs_mul _ _
  have hQuad : |c'*t^2| = V^2 := by
    rw [abs_mul,hc',abs_pow]
    exact (mul_pow a |t| 2).symm
  have hDrift : |c'*t| = a*V := by rw [abs_mul,hc',pow_two]; dsimp [V]; ring
  have hA : a ≤ Real.sqrt (C*η) := (Real.le_sqrt (by exact ha) (by positivity)).mpr hce
  have hBounds : D ≤ C → V ≤ C →
      |b'+d*t-c'*t^2| ≤ 1+C+C^2 ∧ |c'*t| ≤ C * Real.sqrt (C*η) := by
    intro hD hV
    constructor
    · have h := abs_divergence_bound b' (d*t) (c'*t^2)
      rw [hLinear,hQuad] at h
      exact h.trans (add_le_add (add_le_add (hB.trans hθ) hD)
        (pow_le_pow_left₀ hV₀ hV 2))
    · rw [hDrift,mul_comm C]
      exact mul_le_mul hA hV hV₀ (Real.sqrt_nonneg _)
  rcases hshape with ⟨hDom,hRF,hRT⟩ | ⟨hDom,hRF,hRT⟩
  · have hVD : V ≤ D := mul_le_mul_of_nonneg_right hDom (abs_nonneg _)
    have hDUpper : D ≤ ρ/4 :=
      (mul_le_mul_of_nonneg_left ht₁ (abs_nonneg _)).trans hRT
    have hDLower : 4*θ ≤ D := by
      have H := mul_le_mul_of_nonneg_left ht₀ (abs_nonneg d)
      rw [mul_left_comm |d| ρ R] at H
      have hRatio : ρ * (ρ / (4*Real.exp 2)) = 4*θ := by
        dsimp [θ]
        field_simp
        ring
      rw [← hRatio]
      exact (mul_le_mul_of_nonneg_left hRF hρ.le).trans H
    have hVquad : V^2 ≤ D/4 := by
      have h : V^2 ≤ D^2 := pow_le_pow_left₀ hV₀ hVD 2
      have h₁ : 0 ≤ (1/4 : ℝ)-D := by linarith
      exact h.trans (by nlinarith [mul_nonneg hD₀ h₁])
    have hL := abs_linear_le_divergence_add b' (d*t) (c'*t^2)
    rw [hLinear,hQuad] at hL
    have hDC : D ≤ C := by linarith
    exact ⟨by linarith,hBounds hDC (hVD.trans hDC)⟩
  · have hDV : D ≤ V := mul_le_mul_of_nonneg_right hDom (abs_nonneg _)
    have hVUpper : V ≤ C := (mul_le_mul_of_nonneg_left ht₁ ha).trans hRT
    have hVLower : 4 ≤ V := by
      have H := mul_le_mul_of_nonneg_left ht₀ ha
      rw [mul_left_comm a ρ R] at H
      have hRatio : ρ * (4/ρ) = 4 := by field_simp [hρ.ne']
      rw [← hRatio]
      exact (mul_le_mul_of_nonneg_left hRF hρ.le).trans H
    have hQ := abs_quadratic_le_divergence_add b' (d*t) (c'*t^2)
    rw [hLinear,hQuad] at hQ
    have hQuadLower : 4*V ≤ V^2 := by nlinarith [mul_nonneg hV₀ (sub_nonneg.mpr hVLower)]
    exact ⟨by linarith,hBounds (hDV.trans hVUpper) hVUpper⟩

set_option maxHeartbeats 900000 in
/-- A near-identity nonconstant shear has a quantized annular window:
either a fixed radius throughout the early interval or a decreasing
radius throughout the middle interval. The error bounds are uniform
over every integer time in the selected window. -/
theorem exists_rounded_horocycle_shearing_windows
    (ρ b d c : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hb : |b| ≤ ρ^2/(16*Real.exp 2)) (hd : |d| ≤ 1) (hnon : d ≠ 0 ∨ c ≠ 0)
    (hdSmall : Real.exp (2*(8000 : ℝ))*|d| ≤ ρ/4)
    (hcSmall : Real.exp (2*(8000 : ℝ))*Real.sqrt |c| ≤ 4/ρ) :
    (∃ m : ℕ, 8000 ≤ m ∧ ∀ n : ℕ, 0 < n → (n : ℝ) < (m : ℝ)/100 →
      RoundedShearingBounds ρ b d c n (Real.exp (2*(m : ℝ)))) ∨
    (∃ m : ℕ, 8000 ≤ m ∧ ∀ n : ℕ, (m : ℝ)/8 < (n : ℝ) → (n : ℝ) < (m : ℝ)/6 →
      RoundedShearingBounds ρ b d c n (Real.exp (-(n : ℝ)) * Real.exp (2*(m : ℝ)))) := by
  let z := Real.sqrt |c|
  let e := Real.exp (2 : ℝ)
  let C := 4*e/ρ
  let η := max |d| z
  have hZ : 0 ≤ z := Real.sqrt_nonneg _
  have hE : 1 ≤ e := Real.one_le_exp_iff.mpr (by norm_num)
  have hEp : 0 < e := Real.exp_pos _
  have hC : 4 ≤ C := (le_div_iff₀ hρ).mpr (by linarith)
  have hη : 0 ≤ η := (abs_nonneg d).trans (le_max_left _ _)
  by_cases hSplit : z^20 ≤ |d|^21
  · have hD : 0 < |d| := by
      apply abs_pos.mpr
      intro hZero
      have hCNe := hnon.resolve_left (fun h => h hZero)
      have hzPos : 0 < z := Real.sqrt_pos.mpr (abs_pos.mpr hCNe)
      rw [hZero,abs_zero,zero_pow (by decide : (21 : ℕ) ≠ 0)] at hSplit
      exact (not_le_of_gt (pow_pos hzPos 20)) hSplit
    obtain ⟨m,hm,hMleft,hMright⟩ :=
      exists_even_exp_scale_bracket hD (by positivity : 0 < ρ/4) 8000 hdSmall
    rw [exp_even_succ] at hMright
    left
    refine ⟨m,hm,fun n _ hTime => ?_⟩
    let a := z * Real.exp (n : ℝ)
    let R := Real.exp (2*(m : ℝ))
    have ha : 0 ≤ a := mul_nonneg hZ (Real.exp_pos _).le
    have hR : 0 < R := Real.exp_pos _
    have hRatio : Real.exp (20*(n : ℝ)) ≤ |d|⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hD).mpr
      have h := mul_le_mul_of_nonneg_right (exp_twenty_le_of_linear_time hTime) hD.le
      exact h.trans (hMleft.trans (by linarith))
    have hDomPow : a^20 ≤ |d|^20 := calc
      a^20 = z^20 * Real.exp (20*(n : ℝ)) := by dsimp [a]; rw [mul_pow,exp_nat_adapted]; norm_num
      _ ≤ |d|^21 * Real.exp (20*(n : ℝ)) := mul_le_mul_of_nonneg_right hSplit (Real.exp_pos _).le
      _ ≤ |d|^21 * |d|⁻¹ := mul_le_mul_of_nonneg_left hRatio (pow_nonneg hD.le _)
      _ = |d|^20 := by rw [pow_succ, mul_assoc,mul_inv_cancel₀ hD.ne',mul_one]
    have hDom : a ≤ |d| := (pow_le_pow_iff_left₀ ha hD.le (by decide : (20 : ℕ) ≠ 0)).mp hDomPow
    have hRF : ρ/(4*e) ≤ |d| * R := (div_le_iff₀ (by positivity)).mpr (by
      have h : ρ/4 < e*(R*|d|) := by simpa only [R,e,mul_assoc] using hMright
      have hMul : |d| * R * (4*e) = 4*(e*(R*|d|)) := by ring
      rw [hMul]
      linarith)
    have hRT : |d| * R ≤ ρ/4 := by simpa only [R,mul_comm |d|] using hMleft
    have hErr : a^2 ≤ C*η := calc
      _ ≤ |d|^2 := pow_le_pow_left₀ ha hDom 2
      _ ≤ |d| := by have H := mul_le_mul_of_nonneg_left hd hD.le; simpa only [← pow_two,mul_one] using H
      _ ≤ η := le_max_left _ _
      _ ≤ C*η := by
        have H := mul_le_mul_of_nonneg_right (show 1 ≤ C by linarith) hη
        simpa only [one_mul] using H
    exact roundedShearingBounds_of_coefficient_control hρ hρ₁ hb hR hErr
      (Or.inl ⟨hDom,hRF,hRT⟩)
  · have hz : 0 < z := by
      by_contra! h
      have hz₀ : z = 0 := h.antisymm hZ
      rw [hz₀,zero_pow (by decide : (20 : ℕ) ≠ 0)] at hSplit
      exact hSplit (pow_nonneg (abs_nonneg _) _)
    obtain ⟨m₀,hm₀,hMleft,hMright⟩ :=
      exists_even_exp_scale_bracket hz (by positivity : 0 < 4/ρ) 8000 hcSmall
    let m := m₀+1
    let R₀ := Real.exp (2*(m : ℝ))
    have hm : 8000 ≤ m := hm₀.trans (Nat.le_succ _)
    have hRF₀ : 4/ρ ≤ z*R₀ := by
      simpa only [m,R₀,mul_comm z] using hMright.le
    have hRT₀ : z*R₀ ≤ C := calc
      _ = e * (Real.exp (2*(m₀ : ℝ)) * z) := by dsimp [m,R₀,e]; rw [exp_even_succ]; ring
      _ ≤ e * (4/ρ) := mul_le_mul_of_nonneg_left hMleft hEp.le
      _ = C := by dsimp [C]; ring
    right
    refine ⟨m,hm,fun n hTime₁ hTime₂ => ?_⟩
    let a := z * Real.exp (n : ℝ)
    let R := Real.exp (-(n : ℝ)) * R₀
    have ha : 0 ≤ a := mul_nonneg hZ (Real.exp_pos _).le
    have hR : 0 < R := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hTime : Real.exp (2*(m : ℝ)) ≤ Real.exp (21*(n : ℝ)) := Real.exp_le_exp.mpr (by
      have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have hRat : 1 ≤ z*Real.exp (21*(n : ℝ)) := calc
      1 ≤ 4/ρ := (le_div_iff₀ hρ).mpr (by linarith)
      _ ≤ z*R₀ := hRF₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hTime hZ
    have hDomPow : |d|^21 ≤ a^21 := calc
      _ ≤ z^20 := (lt_of_not_ge hSplit).le
      _ ≤ z^20*(z*Real.exp (21*(n : ℝ))) := by
        have H := mul_le_mul_of_nonneg_left hRat (pow_nonneg hZ 20)
        simpa only [mul_one] using H
      _ = a^21 := by
        dsimp [a]
        rw [mul_pow,exp_nat_adapted,show z^21 = z^20*z from pow_succ _ _,mul_assoc]
        norm_num
    have hDom : |d| ≤ a :=
      (pow_le_pow_iff_left₀ (abs_nonneg _) ha (by decide : (21 : ℕ) ≠ 0)).mp hDomPow
    have hEq : a*R = z*R₀ := by
      dsimp [a,R]
      rw [mul_assoc,← mul_assoc (Real.exp _),← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    have hErr : a^2 ≤ C*η := calc
      _ = z^2 * Real.exp (2*(n : ℝ)) := by dsimp [a]; rw [mul_pow,exp_nat_adapted]; norm_num
      _ ≤ z^2 * R₀ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hM : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith)) (sq_nonneg _)
      _ = z*(z*R₀) := by ring
      _ ≤ z*C := mul_le_mul_of_nonneg_left hRT₀ hZ
      _ ≤ C*η := by rw [mul_comm z C]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    exact roundedShearingBounds_of_coefficient_control hρ hρ₁ hb hR hErr
      (Or.inr ⟨hDom,hEq.symm ▸ hRF₀,hEq.symm ▸ hRT₀⟩)

end Bugeaud

end

/- BugeaudHorocycleShearing -/
section

/- Polynomial divergence of nearby upper-horocycle orbits in SL₂. -/

namespace Bugeaud

open Set Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

theorem upperUnipotent_conjugation_matrix (g : SL(2,ℝ)) (t : ℝ) :
    (transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one (-t) * g *
      transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t).val =
      !![g 0 0-t*g 1 0, g 0 1+(g 0 0-g 1 1)*t-g 1 0*t^2;
        g 1 0, g 1 1+g 1 0*t] := by
  rw [coe_mul,coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two] <;> ring


end Bugeaud

end

/- BugeaudRoundedShearingAmbient -/
section

/- From rounded polynomial divergence to an upper-horocycle displacement
with uniformly small error in the arithmetic ambient group. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups

private noncomputable def roundedShearingConstant (ρ : ℝ) : ℝ := 4*Real.exp 2/ρ

private noncomputable def roundedShearingUpperBound (ρ : ℝ) : ℝ :=
  let C := roundedShearingConstant ρ
  1+C+C^2

/-- Every rounded shearing displacement lies in this fixed annulus. -/
noncomputable def roundedShearingDisplacements (ρ : ℝ) : Set ℝ :=
  {s | ρ^2/(16*Real.exp 2) ≤ |s| ∧ |s| ≤ roundedShearingUpperBound ρ}

theorem isCompact_roundedShearingDisplacements (ρ : ℝ) :
    IsCompact (roundedShearingDisplacements ρ) := by
  let M := roundedShearingUpperBound ρ
  have hClosed : IsClosed (roundedShearingDisplacements ρ) :=
    (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
  exact (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset hClosed
    (fun s hs => abs_le.mp hs.2)

theorem zero_notMem_roundedShearingDisplacements {ρ : ℝ} (hρ : 0 < ρ) :
    0 ∉ roundedShearingDisplacements ρ := by
  intro h
  have hPos : 0 < ρ^2/(16*Real.exp 2) := by positivity
  exact (not_le_of_gt hPos) (by simpa only [abs_zero] using h.1)

private noncomputable def roundedShearingAmbientError (ρ : ℝ) (g : SL(2,ℝ)) : ℝ :=
  let C := roundedShearingConstant ρ
  let M := roundedShearingUpperBound ρ
  let η := max |g 0 0 - g 1 1| (Real.sqrt |g 1 0|)
  (1+M) * (max |g 0 0-1| |g 1 1-1| + C*η + C*Real.sqrt (C*η))

private theorem continuous_roundedShearingAmbientError (ρ : ℝ) :
    Continuous (roundedShearingAmbientError ρ) := by
  have hentry (i j : Fin 2) : Continuous (fun g : SL(2,ℝ) => g i j) :=
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp continuous_subtype_val)
  unfold roundedShearingAmbientError
  fun_prop

private theorem remove_upper_right_entry (g : SL(2,ℝ)) :
    (g * Matrix.SpecialLinearGroup.transvection
      (i := (0 : Fin 2)) (j := 1) zero_ne_one (-g 0 1)).val =
      !![g 0 0, g 0 1*(1-g 0 0); g 1 0, g 1 1-g 1 0*g 0 1] := by
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

variable (p : ℕ) [Fact p.Prime]

private theorem upperUnipotent_neg_mul (s : ℝ) :
    upperUnipotent p (-s) * upperUnipotent p s = 1 := by
  apply Prod.ext
  · change Matrix.SpecialLinearGroup.transvection
      (i := (0 : Fin 2)) (j := 1) zero_ne_one (-s) *
        Matrix.SpecialLinearGroup.transvection zero_ne_one s = 1
    rw [← transvection_add,neg_add_cancel]
    simp
  · simp [upperUnipotent]

set_option maxHeartbeats 650000 in
/-- The rounded polynomial bounds give an actual factorization of the
ambient relative displacement after following the two horocycles. -/
theorem rounded_shearing_ambient_factorization
    (g : Ambient p) {ρ R : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (hB : RoundedShearingBounds ρ (g.1 0 1) (g.1 0 0-g.1 1 1) (g.1 1 0) n R)
    (t : ℝ) (ht₀ : ρ*R ≤ |t|) (ht₁ : |t| ≤ R) :
    ∃ (s : ℝ) (e : Ambient p), s ∈ roundedShearingDisplacements ρ ∧ e.2 = g.2 ∧
      (∀ i j : Fin 2, |e.1 i j-(1 : SL(2,ℝ)) i j| ≤ roundedShearingAmbientError ρ g.1) ∧
      upperUnipotent p t * (realTime p n * g * (realTime p n)⁻¹) * upperUnipotent p (-t) =
        e * upperUnipotent p s := by
  let C := roundedShearingConstant ρ
  let M := roundedShearingUpperBound ρ
  let η := max |g.1 0 0 - g.1 1 1| (Real.sqrt |g.1 1 0|)
  let D := max |g.1 0 0-1| |g.1 1 1-1|
  let q := C*η
  let r := C*Real.sqrt q
  let E := D+q+r
  let w := realTime p n * g * (realTime p n)⁻¹
  let u := upperUnipotent p t * w * upperUnipotent p (-t)
  let s := u.1 0 1
  let e := u * upperUnipotent p (-s)
  have hC : 0 ≤ C := by dsimp [C,roundedShearingConstant]; positivity
  have hM : 0 ≤ M := by dsimp [M,roundedShearingUpperBound]; positivity
  have hD : 0 ≤ D := (abs_nonneg _).trans (le_max_left _ _)
  have hη : 0 ≤ η := (abs_nonneg _).trans (le_max_left _ _)
  have hq : 0 ≤ q := mul_nonneg hC hη
  have hr : 0 ≤ r := mul_nonneg hC (Real.sqrt_nonneg _)
  have hE : 0 ≤ E := by dsimp [E]; linarith
  have hG := realConjugation_coordinates p n g
  have hw00 : w.1 0 0 = g.1 0 0 := by
    simpa [scaledOffDiagonal,w] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hG
  have hw01 : w.1 0 1 = Real.exp (-(2*(n : ℝ)))*g.1 0 1 := by
    simpa [scaledOffDiagonal,w] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hG
  have hw10 : w.1 1 0 = Real.exp (2*(n : ℝ))*g.1 1 0 := by
    simpa [scaledOffDiagonal,w] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) hG
  have hw11 : w.1 1 1 = g.1 1 1 := by
    simpa [scaledOffDiagonal,w] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hG
  have H := upperUnipotent_conjugation_matrix w.1 (-t)
  have hUM : u.1.val = !![w.1 0 0-(-t)*w.1 1 0, w.1 0 1+(w.1 0 0-w.1 1 1)*(-t)-w.1 1 0*(-t)^2;
      w.1 1 0, w.1 1 1+w.1 1 0*(-t)] := by
    simpa [u,upperUnipotent] using H
  have hSFormula : s = w.1 0 1+(w.1 0 0-w.1 1 1)*(-t)-w.1 1 0*(-t)^2 := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hUM
  obtain ⟨_,hSmall,hWindow⟩ := hB
  obtain ⟨hS₀,hS₁,hDrift⟩ := hWindow (-t) (by simpa only [abs_neg] using ht₀)
    (by simpa only [abs_neg] using ht₁)
  rw [← hw10] at hSmall hDrift hS₀ hS₁
  rw [← hw01,← hw00,← hw11,← hSFormula] at hS₀ hS₁
  change |w.1 1 0| ≤ q at hSmall
  change |w.1 1 0*(-t)| ≤ r at hDrift
  change |s| ≤ M at hS₁
  have hS : s ∈ roundedShearingDisplacements ρ := ⟨hS₀,hS₁⟩
  have hU₀ : u.1 0 0 = w.1 0 0-(-t)*w.1 1 0 := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hUM
  have hU₁ : u.1 1 1 = w.1 1 1+w.1 1 0*(-t) := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hUM
  have hUc : u.1 1 0 = w.1 1 0 := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) hUM
  have hU00 : |u.1 0 0-1| ≤ E := by
    rw [hU₀,hw00,show g.1 0 0-(-t)*w.1 1 0-1 = (g.1 0 0-1) - w.1 1 0*(-t) by ring]
    have h : |(g.1 0 0-1) - w.1 1 0*(-t)| ≤ |g.1 0 0-1| + |w.1 1 0*(-t)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (g.1 0 0-1) (-(w.1 1 0*(-t)))
    have hDiag : |g.1 0 0-1| ≤ D := le_max_left _ _
    exact h.trans (by dsimp [E]; linarith)
  have hU11 : |u.1 1 1-1| ≤ E := by
    rw [hU₁,hw11,show g.1 1 1+w.1 1 0*(-t)-1 = (g.1 1 1-1) + w.1 1 0*(-t) by ring]
    have hDiag : |g.1 1 1-1| ≤ D := le_max_right _ _
    exact (abs_add_le _ _).trans (by dsimp [E]; linarith)
  have hULower : |u.1 1 0| ≤ q := hUc.symm ▸ hSmall
  have hEq : e.1.val = !![u.1 0 0, s*(1-u.1 0 0); u.1 1 0,u.1 1 1-u.1 1 0*s] :=
    remove_upper_right_entry u.1
  have hBE : E ≤ (1+M)*E := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1+M by linarith) hE
    simpa only [one_mul] using h
  have hQE : q ≤ E := by dsimp [E]; linarith
  have hErr : ∀ i j : Fin 2, |e.1 i j-(1 : SL(2,ℝ)) i j| ≤ (1+M)*E := by
    intro i j
    change |e.1.val i j-(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ _
    rw [hEq,Matrix.one_fin_two]
    fin_cases i <;> fin_cases j
    · exact hU00.trans hBE
    · change |s*(1-u.1 0 0)-0| ≤ _
      rw [sub_zero,abs_mul,abs_sub_comm 1]
      exact (mul_le_mul hS₁ hU00 (abs_nonneg _) hM).trans
        (mul_le_mul_of_nonneg_right (show M ≤ 1+M by linarith) hE)
    · change |u.1 1 0-0| ≤ _
      rw [sub_zero]
      exact hULower.trans (hQE.trans hBE)
    · change |u.1 1 1-u.1 1 0*s-1| ≤ _
      rw [show u.1 1 1-u.1 1 0*s-1 = (u.1 1 1-1) - u.1 1 0*s by ring]
      have h : |(u.1 1 1-1) - u.1 1 0*s| ≤ |u.1 1 1-1| + |u.1 1 0| * |s| := by
        simpa only [sub_eq_add_neg,abs_neg,abs_mul] using abs_add_le (u.1 1 1-1) (-(u.1 1 0*s))
      have hB := mul_le_mul hULower hS₁ (abs_nonneg _) hq
      calc
        _ ≤ |u.1 1 1-1| + |u.1 1 0| * |s| := h
        _ ≤ E + q*M := add_le_add hU11 hB
        _ ≤ E + E*M := add_le_add_right (mul_le_mul_of_nonneg_right hQE hM) E
        _ = (1+M)*E := by ring
  refine ⟨s,e,hS,?_,hErr,?_⟩
  · have hwP : w.2 = g.2 := padicConjugation_coordinates p n g
    simpa [e,u,upperUnipotent] using hwP
  · change u = (u * upperUnipotent p (-s)) * upperUnipotent p s
    rw [mul_assoc,upperUnipotent_neg_mul,mul_one]

private theorem exists_product_matrix_neighborhood
    (O : Set (Ambient p)) (hO : IsOpen O) (hOne : 1 ∈ O) :
    ∃ (δ : ℝ) (P : Set SL(2,ℚ_[p])), 0 < δ ∧ IsOpen P ∧ 1 ∈ P ∧
      ∀ e : Ambient p, (∀ i j : Fin 2, |e.1 i j-(1 : SL(2,ℝ)) i j| < δ) → e.2 ∈ P → e ∈ O := by
  have hN : O ∈ 𝓝 ((1 : SL(2,ℝ)),(1 : SL(2,ℚ_[p]))) := hO.mem_nhds hOne
  rw [nhds_prod_eq,mem_prod_iff] at hN
  obtain ⟨D,hD,P₀,hP₀,hProd⟩ := hN
  obtain ⟨P,hPsub,hP,hP1⟩ := mem_nhds_iff.mp hP₀
  let val : SL(2,ℝ) → Fin 2 → Fin 2 → ℝ := fun g => g.val
  have hInd : IsInducing val :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).isEmbedding.isInducing
  rw [hInd.nhds_eq_comap] at hD
  obtain ⟨D',hD',hDsub⟩ := Filter.mem_comap.mp hD
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hD'
  refine ⟨δ,P,hδ,hP,hP1,?_⟩
  intro e hR hPe
  have hX : val e.1 ∈ Metric.ball (val 1) δ := by
    apply Metric.mem_ball.mpr
    exact (dist_pi_lt_iff hδ).mpr fun i => (dist_pi_lt_iff hδ).mpr fun j =>
      (Real.dist_eq _ _).symm ▸ hR i j
  exact hProd (show e ∈ D ×ˢ P₀ from ⟨hDsub (hBall hX),hPsub hPe⟩)

private theorem rounded_shear_coefficients_nontrivial (g : Ambient p)
    (hPos : 0 < g.1 0 0) (hNot : ¬ ∃ s : ℝ, g.1 = (upperUnipotent p s).1) :
    g.1 0 0-g.1 1 1 ≠ 0 ∨ g.1 1 0 ≠ 0 := by
  by_contra! h
  have hEq : g.1 0 0 = g.1 1 1 := sub_eq_zero.mp h.1
  have hDet := g.1.prop
  rw [Matrix.det_fin_two,h.2,mul_zero,sub_zero,← hEq] at hDet
  have h11 : g.1 1 1 = 1 := by rw [← hEq]; nlinarith
  have hF : relativeHorocycleTransverse p ((g.1,1) : Ambient p) = (0,1,1) :=
    Prod.ext h.2 (Prod.ext h11 rfl)
  have hReal := congrArg Prod.fst (eq_upperUnipotent_of_relativeHorocycleTransverse_eq_identity p hF)
  exact hNot ⟨g.1 0 1,hReal⟩

/-- Every time in this rounded annulus provides a displacement in the
fixed compact annulus, with the remaining ambient error inside `O`. -/
def RoundedAmbientShearAt (ρ : ℝ) (g : Ambient p) (O : Set (Ambient p)) (n : ℕ) (R : ℝ) : Prop :=
  0 < R ∧ ∀ t : ℝ, ρ*R ≤ |t| → |t| ≤ R →
    ∃ s ∈ roundedShearingDisplacements ρ, ∃ e ∈ O,
      upperUnipotent p t * (realTime p n * g * (realTime p n)⁻¹) * upperUnipotent p (-t) =
        e * upperUnipotent p s

/-- The ambient factorizations act on the two synchronized quotient
points after following their respective horocycles for time `t`. -/
theorem RoundedAmbientShearAt.pair
    {ρ R : ℝ} {g : Ambient p} {O : Set (Ambient p)} {n : ℕ}
    (h : RoundedAmbientShearAt p ρ g O n R) {x y : SliceQuotient p} (hxy : y = g • x)
    {t : ℝ} (ht₀ : ρ*R ≤ |t|) (ht₁ : |t| ≤ R) :
    ∃ s ∈ roundedShearingDisplacements ρ, ∃ e ∈ O,
      upperUnipotent p t • (realTime p n • y) =
        e • (upperUnipotent p s • (upperUnipotent p t • (realTime p n • x))) := by
  obtain ⟨s,hs,e,he,hFactor⟩ := h.2 t ht₀ ht₁
  let d := realTime p n
  have hAct := congrArg (fun a : Ambient p => a • (upperUnipotent p t • (d • x))) hFactor
  change ((upperUnipotent p t * (d*g*d⁻¹)) * upperUnipotent p (-t)) •
      (upperUnipotent p t • (d • x)) = (e*upperUnipotent p s) • (upperUnipotent p t • (d • x)) at hAct
  simp only [mul_smul] at hAct
  have hCancel : upperUnipotent p (-t) • (upperUnipotent p t • (d • x)) = d • x := by
    rw [← mul_smul,upperUnipotent_neg_mul,one_smul]
  rw [hCancel,inv_smul_smul,← hxy] at hAct
  exact ⟨s,hs,e,he,hAct⟩

set_option maxHeartbeats 1000000 in
/-- Given any prescribed near-identity error neighborhood, choose a
starting neighborhood with relatively compact p-adic projection.
Every nearby nonconstant shear has one of the rounded scale windows. -/
theorem exists_identityNeighborhood_for_rounded_shearing
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (O : Set (Ambient p)) (hO : IsOpen O) (hOne : 1 ∈ O) :
    ∃ (W : Set (Ambient p)) (C : Set SL(2,ℚ_[p])),
      IsOpen W ∧ 1 ∈ W ∧ IsCompact C ∧ (∀ g ∈ W, g.2 ∈ C) ∧
      ∀ g ∈ W, (¬ ∃ s : ℝ, g.1 = (upperUnipotent p s).1) →
        (∃ m : ℕ, 8000 ≤ m ∧ ∀ n : ℕ, 0 < n → (n : ℝ) < (m : ℝ)/100 →
          RoundedAmbientShearAt p ρ g O n (Real.exp (2*(m : ℝ)))) ∨
        (∃ m : ℕ, 8000 ≤ m ∧ ∀ n : ℕ, (m : ℝ)/8 < (n : ℝ) → (n : ℝ) < (m : ℝ)/6 →
          RoundedAmbientShearAt p ρ g O n (Real.exp (-(n : ℝ))*Real.exp (2*(m : ℝ)))) := by
  obtain ⟨δ,P,hδ,hP,hP1,hTest⟩ := exists_product_matrix_neighborhood p O hO hOne
  have : LocallyCompactSpace (Ambient p) := ambient_locallyCompactSpace p
  obtain ⟨H,hH,hH1⟩ := exists_compact_mem_nhds (1 : Ambient p)
  let W₀ : Set (Ambient p) := {g |
    0 < g.1 0 0 ∧ |g.1 0 1| < ρ^2/(16*Real.exp 2) ∧ |g.1 0 0-g.1 1 1| < 1 ∧
      Real.exp (2*(8000 : ℝ)) * |g.1 0 0-g.1 1 1| < ρ/4 ∧
      Real.exp (2*(8000 : ℝ)) * Real.sqrt |g.1 1 0| < 4/ρ ∧
      roundedShearingAmbientError ρ g.1 < δ ∧ g.2 ∈ P}
  have hVal : Continuous (fun g : Ambient p => g.1.val) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).continuous.comp continuous_fst
  have hEntry (i j : Fin 2) : Continuous (fun g : Ambient p => g.1 i j) :=
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp hVal)
  have hOpen : IsOpen W₀ :=
    (isOpen_lt continuous_const (hEntry 0 0)).inter
      ((isOpen_lt (continuous_abs.comp (hEntry 0 1)) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp ((hEntry 0 0).sub (hEntry 1 1))) continuous_const).inter
          ((isOpen_lt (continuous_const.mul (continuous_abs.comp ((hEntry 0 0).sub (hEntry 1 1)))) continuous_const).inter
            ((isOpen_lt (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp (hEntry 1 0)))) continuous_const).inter
              ((isOpen_lt ((continuous_roundedShearingAmbientError ρ).comp continuous_fst) continuous_const).inter
                (hP.preimage continuous_snd))))))
  have hW1 : (1 : Ambient p) ∈ W₀ := by
    have h₀ : 0 < ρ^2/(16*Real.exp 2) := by positivity
    have h₁ : 0 < ρ/4 := by positivity
    have h₂ : 0 < 4/ρ := by positivity
    have hh : ((1,1) : Ambient p) ∈ W₀ := by
      simpa [W₀,roundedShearingAmbientError,coe_one,Matrix.one_fin_two] using
        And.intro h₀ (And.intro h₁ (And.intro h₂ (And.intro hδ hP1)))
    exact hh
  let W := W₀ ∩ interior H
  let C := (Prod.snd : Ambient p → SL(2,ℚ_[p])) '' H
  refine ⟨W,C,hOpen.inter isOpen_interior,⟨hW1,mem_interior_iff_mem_nhds.mpr hH1⟩,
    hH.image continuous_snd,fun g hg => ⟨g,interior_subset hg.2,rfl⟩,?_⟩
  intro g hg hNot
  have hData := hg.1
  change 0 < g.1 0 0 ∧ |g.1 0 1| < ρ^2/(16*Real.exp 2) ∧ |g.1 0 0-g.1 1 1| < 1 ∧
      Real.exp (2*(8000 : ℝ)) * |g.1 0 0-g.1 1 1| < ρ/4 ∧
      Real.exp (2*(8000 : ℝ)) * Real.sqrt |g.1 1 0| < 4/ρ ∧
      roundedShearingAmbientError ρ g.1 < δ ∧ g.2 ∈ P at hData
  obtain ⟨hPos,hb,hd,hdS,hcS,hErr,hPg⟩ := hData
  have hBounds (n : ℕ) (R : ℝ)
      (h : RoundedShearingBounds ρ (g.1 0 1) (g.1 0 0-g.1 1 1) (g.1 1 0) n R) :
      RoundedAmbientShearAt p ρ g O n R := by
    refine ⟨h.1,fun t ht₀ ht₁ => ?_⟩
    obtain ⟨s,e,hs,he2,heErr,he⟩ := rounded_shearing_ambient_factorization p g hρ n h t ht₀ ht₁
    exact ⟨s,hs,e,hTest e (fun i j => (heErr i j).trans_lt hErr) (he2.symm ▸ hPg),he⟩
  have hN := rounded_shear_coefficients_nontrivial p g hPos hNot
  rcases exists_rounded_horocycle_shearing_windows ρ _ _ _ hρ hρ₁ hb.le hd.le hN hdS.le hcS.le with
    ⟨m,hm,hM⟩ | ⟨m,hm,hM⟩
  · exact Or.inl ⟨m,hm,fun n h₁ h₂ => hBounds _ _ (hM n h₁ h₂)⟩
  · exact Or.inr ⟨m,hm,fun n h₁ h₂ => hBounds _ _ (hM n h₁ h₂)⟩

end Bugeaud

end

/- BugeaudEmbeddedHorocycleLeaves -/
section

/- On points with a bounded forward diagonal orbit, the joint upper
horocycle and local-factor orbit map has trivial stabilizer. -/

namespace Bugeaud

open Set Matrix Matrix.SpecialLinearGroup MeasureTheory Topology
open BugeaudStrongApproximation BugeaudCompactTrapping BugeaudEntropyCovers
open scoped MatrixGroups

private theorem horizontal_localized_vector_escapes (p : ℕ) [hp : Fact p.Prime]
    (g : Ambient p) (z : Fin 2 → LocalizedIntegers p) (hz : z ≠ 0)
    (hhorizontal : (pairedVector p g z).1 1 = 0)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) :
    ∃ n : ℕ, (QuotientGroup.mk (s := (diagonal p).range) (realTime p n * g)) ∉ K := by
  obtain ⟨δ,hδ,hBound⟩ := compact_noShortPairedVector p hK
  let C := max ‖(pairedVector p g z).2 0‖ ‖(pairedVector p g z).2 1‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    ((norm_nonneg _).trans (le_max_left _ _)) zero_lt_one
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p (div_pos hδ hC)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  let w : Fin 2 → LocalizedIntegers p := fun i => (p : LocalizedIntegers p)^m * z i
  have hw : w ≠ 0 := by
    intro he
    apply hz
    funext i
    have hunit : IsUnit ((p : LocalizedIntegers p)^m) :=
      by simpa using (IsLocalization.Away.algebraMap_isUnit (S := LocalizedIntegers p) (p : ℤ)).pow m
    apply hunit.mul_left_cancel
    simpa [w] using congrFun he i
  have hwR : (pairedVector p g w).1 = (p : ℝ)^m • (pairedVector p g z).1 := by
    change g.1.val *ᵥ (toReals p ∘ w) = _
    rw [show (toReals p ∘ w) = (p : ℝ)^m • (toReals p ∘ z) from by
      funext i; simp [w],Matrix.mulVec_smul]
    rfl
  have hwP : (pairedVector p g w).2 = (p : ℚ_[p])^m • (pairedVector p g z).2 := by
    change g.2.val *ᵥ (toPadics p ∘ w) = _
    rw [show (toPadics p ∘ w) = (p : ℚ_[p])^m • (toPadics p ∘ z) from by
      funext i; simp [w],Matrix.mulVec_smul]
    rfl
  let A := ‖(pairedVector p g w).1 0‖ + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log (A / δ))
  have hscale : (Real.exp (n : ℝ))⁻¹ * A < δ := by
    have h := Real.exp_lt_exp.mpr hn
    rw [Real.exp_log (div_pos hA hδ)] at h
    have he := (div_lt_iff₀ hδ).mp h
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using he)
  refine ⟨n,fun h => hBound _ h w hw ⟨?_,?_⟩⟩
  · intro i
    simp only [pairedVector,Prod.fst_mul,coe_mul,← Matrix.mulVec_mulVec]
    change ‖((realTime p n).1.val *ᵥ (pairedVector p g w).1) i‖ < δ
    have hn0 : (pairedVector p g w).1 1 = 0 := by rw [hwR]; simp [hhorizontal]
    fin_cases i
    · have hcoord : (((realTime p n).1.val) *ᵥ (pairedVector p g w).1) 0 =
          (Real.exp (n : ℝ))⁻¹ * (pairedVector p g w).1 0 := by
        simp [realTime,diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      change ‖((realTime p n).1.val *ᵥ (pairedVector p g w).1) 0‖ < δ
      rw [hcoord,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr (Real.exp_nonneg _))).trans_lt hscale
    · have hcoord : (((realTime p n).1.val) *ᵥ (pairedVector p g w).1) 1 = 0 := by
        simp [realTime,diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two,hn0]
      change ‖((realTime p n).1.val *ᵥ (pairedVector p g w).1) 1‖ < δ
      rwa [hcoord,norm_zero]
  · intro i
    simp only [pairedVector,Prod.snd_mul,realTime,one_mul]
    change ‖(pairedVector p g w).2 i‖ < δ
    rw [hwP]
    change ‖(p : ℚ_[p])^m * (pairedVector p g z).2 i‖ < δ
    rw [norm_mul,Padic.norm_p_pow]
    have hCi : ‖(pairedVector p g z).2 i‖ ≤ C := by
      fin_cases i
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left hCi (by positivity)).trans_lt ((lt_div_iff₀ hC).mp hm)

/-- No point with a forward diagonal orbit in a compact set is fixed by
a nonidentity combination of upper horocycle and local-factor elements. -/
theorem upper_padic_stabilizer_eq_one_of_bounded_forward_orbit (p : ℕ) [Fact p.Prime]
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (x : SliceQuotient p)
    (horbit : ∀ n : ℕ, realTime p n • x ∈ K) (s : ℝ) (u : SL(2, ℚ_[p]))
    (hfix : (((upperUnipotent p s).1,u) : Ambient p) • x = x) : s = 0 ∧ u = 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  let a : Ambient p := ((upperUnipotent p s).1,u)
  have hq : (QuotientGroup.mk (s := (diagonal p).range) (a * g)) = QuotientGroup.mk g := hfix
  obtain ⟨γ,hγ⟩ := QuotientGroup.eq.mp hq.symm
  have hga : g * (diagonal p) γ = a * g := by
    rw [hγ]
    group
  have hzero : s = 0 := by
    by_contra hs
    obtain ⟨k,hk⟩ : ∃ k : Fin 2, g.1 1 k ≠ 0 := by
      by_contra! h
      have hdet := g.1.prop
      rw [Matrix.det_fin_two] at hdet
      simp [h 0,h 1] at hdet
    let z : Fin 2 → LocalizedIntegers p := fun i => γ i k - (1 : Matrix (Fin 2) (Fin 2) (LocalizedIntegers p)) i k
    let R : Matrix (Fin 2) (Fin 2) ℝ := (upperUnipotent p s).1.val
    have hmat : g.1.val * ((map (toReals p) γ).val) = R * g.1.val := by
      have h := congrArg (fun b : Ambient p => b.1.val) hga
      change (g.1 * (map (toReals p) γ)).val = ((upperUnipotent p s).1 * g.1).val at h
      simpa only [Prod.fst_mul,coe_mul] using h
    have hcol (i : Fin 2) : (pairedVector p g z).1 i = (R * g.1.val) i k - g.1 i k := by
      have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i k) hmat
      rw [← hm]
      fin_cases k <;> fin_cases i <;>
        simp [z,pairedVector,Matrix.mul_apply,Fin.sum_univ_two,Function.comp_apply,Matrix.one_apply] <;>
        ring
    have hfirst : (pairedVector p g z).1 0 = s * g.1 1 k := by
      rw [hcol]
      simp [R,upperUnipotent,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single]
    have hsecond : (pairedVector p g z).1 1 = 0 := by
      rw [hcol]
      simp [R,upperUnipotent,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single]
    have hz : z ≠ 0 := by
      intro hz
      have h : (pairedVector p g z).1 0 = 0 := by
        simp [hz,pairedVector,Function.comp_def]
      rw [hfirst] at h
      exact (mul_ne_zero hs hk) h
    obtain ⟨n,hn⟩ := horizontal_localized_vector_escapes p g z hz hsecond hK
    exact hn (horbit n)
  subst s
  have hUpper : (upperUnipotent p 0).1 = 1 := by
    apply Subtype.ext
    simp [upperUnipotent]
  have hEq : (diagonal p) γ = ((1,g.2⁻¹ * u * g.2) : Ambient p) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hγ
      simpa only [Prod.fst_mul,Prod.fst_inv,a,hUpper,one_mul,inv_mul_cancel] using h
    · have h := congrArg (fun b : Ambient p => b.2) hγ
      simpa only [Prod.snd_mul,Prod.snd_inv,a,mul_assoc] using h
  have hu := (padic_factor_mem_diagonal_iff p (g.2⁻¹ * u * g.2)).mp ⟨γ,hEq⟩
  refine ⟨rfl,?_⟩
  calc
    u = g.2 * (g.2⁻¹ * u * g.2) * g.2⁻¹ := by group
    _ = 1 := by rw [hu,mul_one,mul_inv_cancel]

/-- Compactly trapped points have nearby local-factor returns whose small
real displacement is outside the upper horocycle subgroup. -/
theorem nearby_padic_returns_off_upper_horocycle_of_recurrence_in (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : ProbabilityMeasure (SliceQuotient p)) (S : Set SL(2,ℚ_[p]))
    (hRec : ∀ B : Set (SliceQuotient p), MeasurableSet B →
      ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), x ∈ B →
        ∀ C : Set SL(2,ℚ_[p]), IsCompact C →
          ∃ u ∉ C, u ∈ S ∧ ((1,u) : Ambient p) • x ∈ B)
    {K : Set (SliceQuotient p)} (hK : IsCompact K)
    (hInv : ∀ x ∈ K, ∀ n : ℕ, realTime p n • x ∈ K)
    {B : Set (SliceQuotient p)} (hB : MeasurableSet B) (hBK : B ⊆ K)
    (W : Set (Ambient p)) (hW : IsOpen W) (hOne : 1 ∈ W)
    (C : Set SL(2,ℚ_[p])) (hC : IsCompact C) (hWC : ∀ g ∈ W, g.2 ∈ C) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), x ∈ B →
      ∃ (u : SL(2,ℚ_[p])) (g : Ambient p), u ∉ C ∧ u ∈ S ∧ g ∈ W ∧
        g • x ∈ B ∧ g • x = ((1,u) : Ambient p) • x ∧
        ¬ ∃ s : ℝ, g.1 = (upperUnipotent p s).1 := by
  classical
  let R : Set (SliceQuotient p × SliceQuotient p) := {z | ∃ g ∈ W, g • z.1 = z.2}
  have hR : IsOpen R := isOpen_quotient_action_relation (diagonal p).range hW
  have hLocal (x : SliceQuotient p) : ∃ U : Set (SliceQuotient p),
      IsOpen U ∧ x ∈ U ∧ U ×ˢ U ⊆ R := by
    have hmem : (x,x) ∈ R := ⟨1,hOne,one_smul _ _⟩
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hR.mem_nhds hmem)
    obtain ⟨A',hA'sub,hA'open,hxA⟩ := mem_nhds_iff.mp hA
    obtain ⟨B',hB'sub,hB'open,hxB⟩ := mem_nhds_iff.mp hB
    exact ⟨A' ∩ B',hA'open.inter hB'open,⟨hxA,hxB⟩,
      fun z hz => hAB ⟨hA'sub hz.1.1,hB'sub hz.2.2⟩⟩
  choose U hU hUx hPair using hLocal
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hUx x⟩)
  have hReturns (i : F) := hRec (B ∩ U i.val) (hB.inter (hU i.val).measurableSet)
  filter_upwards [ae_all_iff.mpr hReturns] with x hx hxB
  obtain ⟨i,hi,hxU⟩ := mem_iUnion₂.mp (hF (hBK hxB))
  obtain ⟨u,hu,huS,hy⟩ := hx ⟨i,hi⟩ ⟨hxB,hxU⟩ C hC
  let y := ((1,u) : Ambient p) • x
  have hxy : (x,y) ∈ R := hPair i ⟨hxU,hy.2⟩
  obtain ⟨g,hg,hgx⟩ := hxy
  refine ⟨u,g,hu,huS,hg,hgx.symm ▸ hy.1,hgx,?_⟩
  rintro ⟨s,hs⟩
  have hfix : (((upperUnipotent p s).1,u⁻¹*g.2) : Ambient p) • x = x := by
    have hprod : (((upperUnipotent p s).1,u⁻¹*g.2) : Ambient p) =
        ((1,u) : Ambient p)⁻¹ * g := by
      apply Prod.ext
      · simp [hs]
      · rfl
    rw [hprod,mul_smul,hgx,inv_smul_smul]
  have hup := (upper_padic_stabilizer_eq_one_of_bounded_forward_orbit p hK x
    (hInv x (hBK hxB)) s _ hfix).2
  have he : u = g.2 := by
    calc
      u = u * (u⁻¹*g.2) := by rw [hup,mul_one]
      _ = g.2 := mul_inv_cancel_left _ _
  exact hu (he.symm ▸ hWC g hg)


/-- Pure p-adic diagonal powers suffice for the nearby return
construction when the measure is invariant under the cone. -/
theorem nearby_padic_power_returns_off_upper_horocycle (p : ℕ) [Fact p.Prime]
    [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
    (ν : ProbabilityMeasure (SliceQuotient p)) (hν : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K)
    (hInv : ∀ x ∈ K, ∀ n : ℕ, realTime p n • x ∈ K)
    {B : Set (SliceQuotient p)} (hB : MeasurableSet B) (hBK : B ⊆ K)
    (W : Set (Ambient p)) (hW : IsOpen W) (hOne : 1 ∈ W)
    (C : Set SL(2,ℚ_[p])) (hC : IsCompact C) (hWC : ∀ g ∈ W, g.2 ∈ C) :
    ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), x ∈ B →
      ∃ (n : ℕ) (g : Ambient p), padicDiagonal p ^ n ∉ C ∧ g ∈ W ∧
        g • x ∈ B ∧ g • x = ((1,padicDiagonal p ^ n) : Ambient p) • x ∧
        ¬ ∃ s : ℝ, g.1 = (upperUnipotent p s).1 := by
  let t (n : ℕ) := padicDiagonal p ^ n
  let T (x : SliceQuotient p) := ((1,padicDiagonal p) : Ambient p) • x
  have hT := measurePreserving_padicDiagonal_of_cone_invariant p ν hν
  have hpow (x : SliceQuotient p) (n : ℕ) : (T^[n]) x = ((1,t n) : Ambient p) • x := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply,t,pow_zero]
      exact (one_smul (Ambient p) x).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change ((1,padicDiagonal p) : Ambient p) • (((1,t n) : Ambient p) • x) = _
      rw [← mul_smul]
      simp [t,pow_succ']
  have hReturn (D : Set (SliceQuotient p)) (hD : MeasurableSet D) :
      ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), x ∈ D →
        ∀ C : Set SL(2,ℚ_[p]), IsCompact C →
          ∃ u ∉ C, u ∈ range t ∧ ((1,u) : Ambient p) • x ∈ D := by
    filter_upwards [hT.conservative.ae_mem_imp_frequently_image_mem hD.nullMeasurableSet]
      with x hx hxD C hC
    obtain ⟨n,hnD,hnC⟩ := ((hx hxD).and_eventually (padicDiagonal_pow_eventually_notMem p C hC)).exists
    exact ⟨t n,hnC,mem_range_self n,hpow x n ▸ hnD⟩
  filter_upwards [nearby_padic_returns_off_upper_horocycle_of_recurrence_in p ν (range t)
    hReturn hK hInv hB hBK W hW hOne C hC hWC] with x hx hxB
  obtain ⟨u,g,hu,⟨n,rfl⟩,hg,hgB,he,hupper⟩ := hx hxB
  exact ⟨n,g,hu,hg,hgB,he,hupper⟩

end Bugeaud

end

/- BugeaudScaleWindowSelection -/
section

/- A common good logarithmic scale by counting failures in orbit prefixes.
The even time grid handles both the constant radius and decreasing radius
cases of the arithmetic horocycle shearing argument. -/

namespace Bugeaud

open Function Set

/-- Number of missed times among the first `N` times of an orbit itinerary. -/
noncomputable def prefixMisses (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun n => ¬ P n)).card

private theorem count_bad_window_le_prefix
    (I : Finset ℕ) (u : ℕ → ℕ) (hu : Injective u)
    {N : ℕ} (hN : ∀ i ∈ I, u i < N) (P : ℕ → Prop) :
    (by classical exact ((I.filter (fun i => ¬ P (u i))).card : ℝ)) ≤ (prefixMisses P N : ℝ) := by
  classical
  apply Nat.cast_le.mpr
  unfold prefixMisses
  apply Finset.card_le_card_of_injOn u _ hu.injOn
  intro i hi
  have h := Finset.mem_filter.mp (show i ∈ I.filter _ from hi)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN i h.1),h.2⟩

/-- If the sum of three prefix failure budgets is smaller than the
window, at least one parameter in the window meets all three good conditions. -/
theorem exists_common_good_nat_scale
    (I : Finset ℕ) (u v w : ℕ → ℕ)
    (hu : Injective u) (hv : Injective v) (hw : Injective w)
    {Nu Nv Nw : ℕ} (huN : ∀ i ∈ I, u i < Nu) (hvN : ∀ i ∈ I, v i < Nv)
    (hwN : ∀ i ∈ I, w i < Nw) (P Q R : ℕ → Prop)
    (hBudget : (prefixMisses P Nu : ℝ) + prefixMisses Q Nv + prefixMisses R Nw < I.card) :
    ∃ i ∈ I, P (u i) ∧ Q (v i) ∧ R (w i) := by
  classical
  by_contra h
  let BP := I.filter (fun i => ¬ P (u i))
  let BQ := I.filter (fun i => ¬ Q (v i))
  let BR := I.filter (fun i => ¬ R (w i))
  have hCover : I ⊆ BP ∪ BQ ∪ BR := by
    intro i hi
    by_cases hp : P (u i)
    · by_cases hq : Q (v i)
      · have hr : ¬ R (w i) := fun hr => h ⟨i,hi,hp,hq,hr⟩
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hr⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hq⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,hp⟩))))
  have hUpper : I.card ≤ BP.card+BQ.card+BR.card :=
    (Finset.card_le_card hCover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hUpperR : (I.card : ℝ) ≤ BP.card+BQ.card+BR.card := by exact_mod_cast hUpper
  have hP := count_bad_window_le_prefix I u hu huN P
  have hQ := count_bad_window_le_prefix I v hv hvN Q
  have hR := count_bad_window_le_prefix I w hw hwN R
  change (BP.card : ℝ) ≤ prefixMisses P Nu at hP
  change (BQ.card : ℝ) ≤ prefixMisses Q Nv at hQ
  change (BR.card : ℝ) ≤ prefixMisses R Nw at hR
  linarith

/-- For a window of width at least `m/800`, a missed-time density at most
`1/10000` suffices on each orbit prefix. Time `2*i` is used on both
orbits, and the doubling observation is at time `m+c*i`, with `c=1`
or `c=2` according to how the shearing radius changes. -/
theorem exists_good_even_shearing_scale
    (P Q R : ℕ → Prop)
    (hP : ∀ N, (prefixMisses P N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hQ : ∀ N, (prefixMisses Q N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hR : ∀ N, (prefixMisses R N : ℝ) ≤ (1/10000 : ℝ)*N)
    {m lo hi c : ℕ} (hm : 0 < m) (hHi : hi ≤ m) (hc₀ : 0 < c) (hc₂ : c ≤ 2)
    (hWidth : (m : ℝ)/800 ≤ ((hi-lo : ℕ) : ℝ)) :
    ∃ i : ℕ, lo ≤ i ∧ i < hi ∧ P (2*i) ∧ Q (2*i) ∧ R (m+c*i) := by
  let I := Finset.Ico lo hi
  let u (i : ℕ) := 2*i
  let w (i : ℕ) := m+c*i
  have hu : Injective u := fun a b h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hw : Injective w := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hc₀ (Nat.add_left_cancel h)
  have huN (i : ℕ) (hi' : i ∈ I) : u i < 2*hi :=
    Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp hi').2 (by decide)
  have hwN (i : ℕ) (hi' : i ∈ I) : w i < m+c*hi :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp hi').2 hc₀) _
  have hBudget : (prefixMisses P (2*hi) : ℝ) + prefixMisses Q (2*hi) +
      prefixMisses R (m+c*hi) < I.card := by
    have hp := hP (2*hi)
    have hq := hQ (2*hi)
    have hr := hR (m+c*hi)
    have hCh : (c : ℝ)*(hi : ℝ) ≤ 2*(m : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul hc₂ hHi)
    have hh : (hi : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hHi
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    push_cast at hp hq hr
    rw [show I.card = hi-lo from Nat.card_Ico lo hi]
    linarith
  obtain ⟨i,hi',hAll⟩ :=
    exists_common_good_nat_scale I u u w hu hu hw huN huN hwN P Q R hBudget
  exact ⟨i,(Finset.mem_Ico.mp hi').1,(Finset.mem_Ico.mp hi').2,hAll⟩

/-- In the constant-radius case, an early time before `m/100` can
meet the two orbit conditions and the full-radius doubling condition. -/
theorem exists_good_even_shearing_scale_constant
    (P Q R : ℕ → Prop)
    (hP : ∀ N, (prefixMisses P N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hQ : ∀ N, (prefixMisses Q N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hR : ∀ N, (prefixMisses R N : ℝ) ≤ (1/10000 : ℝ)*N)
    {m : ℕ} (hm : 8000 ≤ m) :
    ∃ i : ℕ, 0 < i ∧ (2*i : ℝ) < (m : ℝ)/100 ∧ P (2*i) ∧ Q (2*i) ∧ R (m+2*i) := by
  have hNat : m ≤ 800*(m/200-(m/400+1)) := by omega
  have hReal : (m : ℝ)/800 ≤ ((m/200-(m/400+1) : ℕ) : ℝ) := by
    have H : (m : ℝ) ≤ 800*((m/200-(m/400+1) : ℕ) : ℝ) := by exact_mod_cast hNat
    linarith
  obtain ⟨i,hlo,hhi,h⟩ := exists_good_even_shearing_scale P Q R hP hQ hR
    (m := m) (lo := m/400+1) (hi := m/200) (c := 2) (by omega)
    (Nat.div_le_self _ _) (by decide) (by decide) hReal
  have hNatLt : 200*i < m := by omega
  have hRealLt : 200*(i : ℝ) < (m : ℝ) := by exact_mod_cast hNatLt
  exact ⟨i,by omega,by linarith,h⟩

/-- In the decreasing-radius case, the intermediate even time can be
chosen strictly between `m/8` and `m/6`. The doubling time is `m+i`. -/
theorem exists_good_even_shearing_scale_decreasing
    (P Q R : ℕ → Prop)
    (hP : ∀ N, (prefixMisses P N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hQ : ∀ N, (prefixMisses Q N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hR : ∀ N, (prefixMisses R N : ℝ) ≤ (1/10000 : ℝ)*N)
    {m : ℕ} (hm : 8000 ≤ m) :
    ∃ i : ℕ, (m : ℝ)/8 < (2*i : ℝ) ∧ (2*i : ℝ) < (m : ℝ)/6 ∧
      P (2*i) ∧ Q (2*i) ∧ R (m+i) := by
  have hNat : m ≤ 800*(m/12-(m/16+1)) := by omega
  have hReal : (m : ℝ)/800 ≤ ((m/12-(m/16+1) : ℕ) : ℝ) := by
    have H : (m : ℝ) ≤ 800*((m/12-(m/16+1) : ℕ) : ℝ) := by exact_mod_cast hNat
    linarith
  obtain ⟨i,hlo,hhi,h⟩ := exists_good_even_shearing_scale P Q R hP hQ hR
    (m := m) (lo := m/16+1) (hi := m/12) (c := 1) (by omega)
    (Nat.div_le_self _ _) (by decide) (by decide) hReal
  have hNatLo : m < 16*i := by omega
  have hNatHi : 12*i < m := by omega
  have hLo : (m : ℝ) < 16*(i : ℝ) := by exact_mod_cast hNatLo
  have hHi : 12*(i : ℝ) < (m : ℝ) := by exact_mod_cast hNatHi
  exact ⟨i,by linarith,by linarith,by simpa only [one_mul] using h⟩

end Bugeaud

end

/- BugeaudUsableShearingScale -/
section

/- Selecting a quantified rounded scale while retaining the two good
orbit positions and the later unit-scale doubling test. -/

namespace Bugeaud

open BugeaudEntropyCovers BugeaudStrongApproximation
open Set

/-- In both geometric cases a shared good intermediate time `n` and
integer radius exponent `k` can be chosen. The later doubling test is
at time `n+k`. -/
theorem exists_usable_rounded_shearing_scale
    (p : ℕ) [Fact p.Prime] (ρ : ℝ) (g : Ambient p) (O : Set (Ambient p))
    (hWindow :
      (∃ m : ℕ, 8000 ≤ m ∧ ∀ n : ℕ, 0 < n → (n : ℝ) < (m : ℝ)/100 →
        RoundedAmbientShearAt p ρ g O n (Real.exp (2*(m : ℝ)))) ∨
      (∃ m : ℕ, 8000 ≤ m ∧ ∀ n : ℕ, (m : ℝ)/8 < (n : ℝ) → (n : ℝ) < (m : ℝ)/6 →
        RoundedAmbientShearAt p ρ g O n (Real.exp (-(n : ℝ))*Real.exp (2*(m : ℝ)))))
    (P Q R : ℕ → Prop)
    (hP : ∀ N, (prefixMisses P N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hQ : ∀ N, (prefixMisses Q N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hR : ∀ N, (prefixMisses R N : ℝ) ≤ (1/10000 : ℝ)*N) :
    ∃ n k : ℕ, P n ∧ Q n ∧ R (n+k) ∧ RoundedAmbientShearAt p ρ g O n (Real.exp (2*(k : ℝ))) := by
  rcases hWindow with ⟨m,hm,hM⟩ | ⟨m,hm,hM⟩
  · obtain ⟨i,hi,hti,hp,hq,hr⟩ := exists_good_even_shearing_scale_constant P Q R hP hQ hR hm
    have hTime : ((2*i : ℕ) : ℝ) < (m : ℝ)/100 := by push_cast; exact hti
    refine ⟨2*i,m,hp,hq,by rwa [Nat.add_comm],hM (2*i) (by omega) hTime⟩
  · obtain ⟨i,hlo,hhi,hp,hq,hr⟩ := exists_good_even_shearing_scale_decreasing P Q R hP hQ hR hm
    have hi : i ≤ m := Nat.cast_le.mp (by linarith : (i : ℝ) ≤ (m : ℝ))
    have hLo : (m : ℝ)/8 < ((2*i : ℕ) : ℝ) := by push_cast; exact hlo
    have hHi : ((2*i : ℕ) : ℝ) < (m : ℝ)/6 := by push_cast; exact hhi
    have hAdd : 2*i+(m-i) = m+i := by omega
    have hEq : Real.exp (2*((m-i : ℕ) : ℝ)) =
        Real.exp (-((2*i : ℕ) : ℝ)) * Real.exp (2*(m : ℝ)) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using decreasing_shearing_radius_eq_realTime_scale hi
    refine ⟨2*i,m-i,hp,hq,by rwa [hAdd],?_⟩
    rw [hEq]
    exact hM (2*i) hLo hHi

end Bugeaud

end

/- BugeaudSynchronizedShearing -/
section

/- Nearby recurrent p-adic pairs give synchronized pairs of leaf
points in one compact set, with a nonzero limiting real displacement. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory Set Topology
open scoped ENNReal MatrixGroups

variable (p : ℕ) [Fact p.Prime]

theorem realTimeOne_iterate_action (n : ℕ) (x : SliceQuotient p)
    [MeasurableSpace (SliceQuotient p)] :
    ((realTimeOneAction p)^[n]) x = realTime p n • x := by
  induction n with
  | zero => simp [realTime_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change realTime p 1 • (realTime p n • x) = _
    rw [← mul_smul,← realTime_succ p n]

private theorem padic_action_commutes (g : Ambient p) (hg : g.2 = 1)
    (u : SL(2,ℚ_[p])) (x : SliceQuotient p) :
    g • (((1,u) : Ambient p) • x) = ((1,u) : Ambient p) • (g • x) := by
  rw [← mul_smul,← mul_smul]
  congr 1
  apply Prod.ext
  · change g.1*1 = 1*g.1
    rw [mul_one,one_mul]
  · change g.2*u = u*g.2
    rw [hg,one_mul,mul_one]

variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]

theorem exists_synchronized_sheared_arithmetic_pair
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    (law : SliceQuotient p → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (law x)]
    {S : Set (SliceQuotient p)} (hS : IsCompact S)
    (hInv : ∀ x ∈ S, ∀ n : ℕ, realTime p n • x ∈ S)
    {B L : Set (SliceQuotient p)} (hB : MeasurableSet B) (hBpos : 0 < (ν : Measure _) B)
    (hBS : B ⊆ S)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hPrefix : ∀ x ∈ B,
      (∀ N : ℕ, (prefixMisses (fun n =>
        allRadiusLeafGood law (horocycleAction p) L (realTime p n • x)) N : ℝ) ≤
          (1/10000 : ℝ)*N) ∧
      ∀ N : ℕ, (prefixMisses (fun n => horocycleScaleDoubles (law (realTime p n • x)) ρ 1)
        N : ℝ) ≤ (1/10000 : ℝ)*N)
    (hRealLaw : ∀ x ∈ B, ∀ n k : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (realTime p k • (realTime p n • x)) =
        d • (law (realTime p n • x)).map (fun r : ℝ => ((Real.exp k)⁻¹)^2*r))
    (hPadicLaw : ∀ x ∈ B, ∀ n k : ℕ,
      law (((1,padicDiagonal p^k) : Ambient p) • (realTime p n • x)) = law (realTime p n • x))
    (hPadicL : ∀ x ∈ L, ∀ k : ℕ, law (((1,padicDiagonal p^k) : Ambient p) • x) = law x)
    (O : Set (Ambient p)) (hO : IsOpen O) (hOne : 1 ∈ O) :
    ∃ x ∈ L, ∃ y ∈ L, ∃ s ∈ roundedShearingDisplacements ρ, ∃ g ∈ O,
      y = g • (upperUnipotent p s • x) ∧ law x = law y := by
  obtain ⟨W,C,hW,hWone,hC,hWC,hWindow⟩ :=
    exists_identityNeighborhood_for_rounded_shearing p ρ hρ hρ₁ O hO hOne
  have hReturn := nearby_padic_power_returns_off_upper_horocycle p ν hCone
    hS hInv hB hBS W hW hWone C hC hWC
  have hExists : ∃ x ∈ B, ∃ (j : ℕ) (g : Ambient p), padicDiagonal p ^ j ∉ C ∧ g ∈ W ∧
      g • x ∈ B ∧ g • x = ((1,padicDiagonal p ^ j) : Ambient p) • x ∧
      ¬ ∃ s : ℝ, g.1 = (upperUnipotent p s).1 := by
    by_contra hn
    have hNull : (ν : Measure (SliceQuotient p)) B = 0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hReturn] with x hx hxB
      exact hn ⟨x,hxB,hx hxB⟩
    exact hBpos.ne' hNull
  obtain ⟨x,hx,j,g,_,hg,hy,hxy,hNot⟩ := hExists
  let y := g • x
  let P (n : ℕ) := allRadiusLeafGood law (horocycleAction p) L (realTime p n • x)
  let Q (n : ℕ) := allRadiusLeafGood law (horocycleAction p) L (realTime p n • y)
  let R (n : ℕ) := horocycleScaleDoubles (law (realTime p n • x)) ρ 1
  have hUse (n k : ℕ) (hP : P n) (hQ : Q n) (hR : R (n+k))
      (hRgeom : RoundedAmbientShearAt p ρ g O n (Real.exp (2*(k : ℝ)))) :
      ∃ x ∈ L, ∃ y ∈ L, ∃ s ∈ roundedShearingDisplacements ρ, ∃ g ∈ O,
        y = g • (upperUnipotent p s • x) ∧ law x = law y := by
    have hRadius := horocycleScaleDoubles_of_later_unit_doubling p law x n k ρ
      (hRealLaw x hx n k) hR
    have hYN : realTime p n • y = ((1,padicDiagonal p^j) : Ambient p) • (realTime p n • x) := by
      rw [show y = ((1,padicDiagonal p^j) : Ambient p) • x from hxy]
      exact padic_action_commutes p (realTime p n) rfl _ _
    have hLN : law (realTime p n • x) = law (realTime p n • y) := by
      rw [hYN,hPadicLaw x hx n j]
    obtain ⟨t,ht,htR,hxL,hyL⟩ :=
      exists_synchronized_horocycle_annulus_parameter law (horocycleAction p) L
        (realTime p n • x) (realTime p n • y) hLN hP hQ (Real.exp_pos _) hRadius
    let X := upperUnipotent p t • (realTime p n • x)
    let Y := upperUnipotent p t • (realTime p n • y)
    have hY : Y = ((1,padicDiagonal p^j) : Ambient p) • X := by
      change upperUnipotent p t • (realTime p n • y) = _
      rw [hYN]
      exact padic_action_commutes p (upperUnipotent p t) rfl _ _
    have hEqual : law X = law Y := by rw [hY,hPadicL X hxL j]
    obtain ⟨s,hs,e,he,hFactor⟩ := RoundedAmbientShearAt.pair p hRgeom
      (show y = g • x from rfl) ht.le htR
    exact ⟨X,hxL,Y,hyL,s,hs,e,he,hFactor,hEqual⟩
  obtain ⟨n,k,hP,hQ,hR,hGeom⟩ := exists_usable_rounded_shearing_scale p ρ g O
    (hWindow g hg hNot) P Q R (hPrefix x hx).1 (hPrefix y hy).1 (hPrefix x hx).2
  exact hUse n k hP hQ hR hGeom

end Bugeaud

end

/- BugeaudPrefixDensity -/
section

/- A forward maximal ergodic estimate for the indicator of the
complement of a good set. -/

namespace Bugeaud

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

private noncomputable def prefixPeak {X : Type*} (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0,_ => 0
  | n+1,x => max 0 (f x + prefixPeak T f n (T x))

private theorem prefixPeak_nonneg {X : Type*} (T : X → X) (f : X → ℝ) :
    ∀ n x, 0 ≤ prefixPeak T f n x
  | 0,_ => le_rfl
  | _+1,_ => le_max_left _ _

private theorem prefixPeak_mono {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    Monotone (fun n => prefixPeak T f n x) := by
  apply monotone_nat_of_le_succ
  suffices H : ∀ n x, prefixPeak T f n x ≤ prefixPeak T f (n+1) x from fun n => H n x
  intro n
  induction n with
  | zero => exact prefixPeak_nonneg T f 1
  | succ n ih =>
    intro x
    exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

private theorem prefixPeak_ge_sum {X : Type*} (T : X → X) (f : X → ℝ) :
    ∀ n x, ∑ j ∈ Finset.range n, f ((T^[j]) x) ≤ prefixPeak T f n x := by
  intro n
  induction n with
  | zero => simp [prefixPeak]
  | succ n ih =>
    intro x
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero,id_eq]
    rw [add_comm]
    exact (add_le_add_right (ih (T x)) _).trans (le_max_right _ _)

private theorem prefixMisses_eq_sum_indicators
    {X : Type*} (T : X → X) (G : Set X) (x : X) (N : ℕ) :
    (prefixMisses (fun n => (T^[n]) x ∈ G) N : ℝ) =
      ∑ n ∈ Finset.range N, Gᶜ.indicator (fun _ : X => (1 : ℝ)) ((T^[n]) x) := by
  classical
  unfold prefixMisses
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : (T^[n]) x ∈ G <;> simp [hn]

/-- In a finite invariant measure, outside a set of measure at most
`μ.real Gᶜ / ε`, every prefix of the orbit misses `G` at most
`ε * N` times. -/
theorem exists_measurable_uniform_prefix_density
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {G : Set X} (hG : MeasurableSet G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set X, MeasurableSet C ∧ μ Cᶜ ≤ ENNReal.ofReal (μ.real Gᶜ / ε) ∧
      ∀ x ∈ C, ∀ N : ℕ, (prefixMisses (fun n => (T^[n]) x ∈ G) N : ℝ) ≤ ε*N := by
  let B := Gᶜ
  let b := B.indicator (fun _ : X => (1 : ℝ))
  let f (x : X) := b x - ε
  let M := prefixPeak T f
  let E (n : ℕ) := {x | 0 < M n x}
  have hB : MeasurableSet B := hG.compl
  have hb : Measurable b := measurable_const.indicator hB
  have hb₁ (x : X) : b x ≤ 1 := by
    by_cases h : x ∈ B <;> simp [b,h]
  have hFm : Measurable f := hb.sub_const _
  have hFi : Integrable f μ :=
    ((integrable_const (1 : ℝ)).indicator hB).sub (integrable_const _)
  have hM₀ (n : ℕ) (x : X) : 0 ≤ M n x := prefixPeak_nonneg T f n x
  have hM₁ (n : ℕ) (x : X) : M n x ≤ n := by
    induction n generalizing x with
    | zero => simp [M,prefixPeak]
    | succ n ih =>
      change max 0 (f x + M n (T x)) ≤ ((n+1 : ℕ) : ℝ)
      rw [Nat.cast_succ]
      have h := ih (T x)
      have hF := hb₁ x
      refine max_le (by positivity) ?_
      change b x - ε + M n (T x) ≤ (n : ℝ)+1
      linarith
  have hMm (n : ℕ) : Measurable (M n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_const.max (hFm.add (ih.comp hT.measurable))
  have hMi (n : ℕ) : Integrable (M n) μ :=
    (integrable_const (n : ℝ)).mono' (hMm n).aestronglyMeasurable <| ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hM₀ n x)]
      exact hM₁ n x
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hMm n)
  have hEmono : Monotone E := fun n m hnm x hx =>
    hx.trans_le (prefixPeak_mono T f x hnm)
  have hMk (n : ℕ) : ∫ x, M n (T x) ∂μ = ∫ x, M n x ∂μ := by
    have h : AEStronglyMeasurable (M n) (μ.map T) := hT.map_eq.symm ▸ (hMi n).aestronglyMeasurable
    rw [← integral_map hT.measurable.aemeasurable h,hT.map_eq]
  have hFiniteBound (n : ℕ) : ε * μ.real (E n) ≤ μ.real B := by
    cases n with
    | zero => simp [E,M,prefixPeak]
    | succ n =>
      let D := E (n+1)
      have hD : MeasurableSet D := hE _
      have hPoint (x : X) : M (n+1) x - M n (T x) ≤ D.indicator f x := by
        by_cases hx : x ∈ D
        · have hx' : 0 < max 0 (f x + M n (T x)) := hx
          have hPos : 0 < f x + M n (T x) := by
            by_contra! h
            rw [max_eq_left h] at hx'
            exact (lt_irrefl 0 hx')
          rw [indicator_of_mem hx]
          change max 0 (f x+M n (T x)) - M n (T x) ≤ f x
          rw [max_eq_right hPos.le,add_sub_cancel_right]
        · have hx' : ¬ 0 < M (n+1) x := hx
          have hZero : M (n+1) x = 0 := (le_of_not_gt hx').antisymm (hM₀ (n+1) x)
          rw [indicator_of_notMem hx,hZero,zero_sub]
          exact neg_nonpos.mpr (hM₀ n (T x))
      have hComp : Integrable (fun x => M n (T x)) μ := hT.integrable_comp_of_integrable (hMi n)
      have hIntegral := integral_mono ((hMi (n+1)).sub hComp) (hFi.indicator hD) hPoint
      change (∫ x, M (n+1) x - M n (T x) ∂μ) ≤ _ at hIntegral
      rw [integral_sub (hMi (n+1)) hComp,hMk] at hIntegral
      have hMonInt : ∫ x, M n x ∂μ ≤ ∫ x, M (n+1) x ∂μ :=
        integral_mono (hMi n) (hMi (n+1)) (fun x => prefixPeak_mono T f x (Nat.le_succ n))
      have hNonnegative : 0 ≤ ∫ x, D.indicator f x ∂μ :=
        (sub_nonneg.mpr hMonInt).trans hIntegral
      have hInd : D.indicator f = (D ∩ B).indicator (fun _ : X => (1 : ℝ)) -
          D.indicator (fun _ : X => ε) := by
        ext x
        by_cases hx : x ∈ D <;> by_cases hy : x ∈ B <;> simp [f,b,hx,hy]
      rw [hInd] at hNonnegative
      change 0 ≤ ∫ x, (D ∩ B).indicator (fun _ : X => (1 : ℝ)) x -
        D.indicator (fun _ : X => ε) x ∂μ at hNonnegative
      rw [integral_sub ((integrable_const (1 : ℝ)).indicator (hD.inter hB))
        ((integrable_const ε).indicator hD),integral_indicator_const 1 (hD.inter hB),
        integral_indicator_const ε hD,smul_eq_mul,smul_eq_mul,mul_one] at hNonnegative
      have hSubset : μ.real (D ∩ B) ≤ μ.real B := measureReal_mono inter_subset_right
      change ε * μ.real D ≤ μ.real B
      linarith
  let Bad := ⋃ n, E n
  have hBad : MeasurableSet Bad := MeasurableSet.iUnion hE
  refine ⟨Badᶜ,hBad.compl,?_,?_⟩
  · rw [compl_compl, hEmono.measure_iUnion]
    refine iSup_le fun n => ?_
    have hReal : μ.real (E n) ≤ μ.real B / ε := (le_div_iff₀ hε).2 (by
      simpa only [mul_comm] using hFiniteBound n)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
    exact ENNReal.ofReal_le_ofReal hReal
  · intro x hx N
    have hNo : ¬ 0 < M N x := fun h => hx (mem_iUnion.mpr ⟨N,h⟩)
    have hSum := prefixPeak_ge_sum T f N x
    change (∑ j ∈ Finset.range N, (b ((T^[j]) x)-ε)) ≤ M N x at hSum
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ← prefixMisses_eq_sum_indicators T G x N] at hSum
    linarith

/-- The same estimate applies to a good set measurable up to a null set. -/
theorem exists_nullMeasurable_uniform_prefix_density
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {G : Set X} (hG : NullMeasurableSet G μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set X, MeasurableSet C ∧ μ Cᶜ ≤ ENNReal.ofReal (μ.real Gᶜ / ε) ∧
      ∀ x ∈ C, ∀ N : ℕ, (prefixMisses (fun n => (T^[n]) x ∈ G) N : ℝ) ≤ ε*N := by
  classical
  obtain ⟨G',hSub,hG',hEq⟩ := hG.exists_measurable_subset_ae_eq
  obtain ⟨C,hC,hLoss,hAll⟩ := exists_measurable_uniform_prefix_density μ hT hG' hε
  have hM : μ.real G'ᶜ = μ.real Gᶜ := congrArg ENNReal.toReal (measure_congr hEq.compl)
  refine ⟨C,hC,hM ▸ hLoss,fun x hx N => le_trans ?_ (hAll x hx N)⟩
  apply Nat.cast_le.mpr
  unfold prefixMisses
  exact Finset.card_le_card fun n hn =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
      fun hn' => (Finset.mem_filter.mp hn).2 (hSub hn')⟩

end Bugeaud

end

/- BugeaudCommonPrefixSet -/
section

/- Two exceptional events of small mass admit a positive-measure set
with simultaneous bounds on every forward prefix. -/

namespace Bugeaud

open Filter Function MeasureTheory Set
open scoped ENNReal

theorem exists_positive_measure_common_prefix_set {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {S G D : Set X} (hS : MeasurableSet S) (hSae : S ∈ ae μ)
    (hG : NullMeasurableSet G μ) (hD : NullMeasurableSet D μ)
    (hGsmall : μ Gᶜ ≤ ENNReal.ofReal (1/40000))
    (hDsmall : μ Dᶜ ≤ ENNReal.ofReal (1/40000))
    (P : X → Prop) (hP : ∀ᵐ x ∂μ, P x) :
    ∃ B : Set X, MeasurableSet B ∧ 0 < μ B ∧ B ⊆ S ∧
      ∀ x ∈ B, P x ∧
        (∀ N : ℕ, (prefixMisses (fun n => (T^[n]) x ∈ G) N : ℝ) ≤ (1/10000 : ℝ)*N) ∧
        ∀ N : ℕ, (prefixMisses (fun n => (T^[n]) x ∈ D) N : ℝ) ≤ (1/10000 : ℝ)*N := by
  have hε : 0 < (1/10000 : ℝ) := by norm_num
  obtain ⟨C,hC,hCbound,hPrefixC⟩ := exists_nullMeasurable_uniform_prefix_density μ hT hG hε
  obtain ⟨E,hE,hEbound,hPrefixE⟩ := exists_nullMeasurable_uniform_prefix_density μ hT hD hε
  have hToReal {U : Set X} (hU : μ U ≤ ENNReal.ofReal (1/40000)) :
      ENNReal.ofReal (μ.real U / (1/10000 : ℝ)) ≤ ENNReal.ofReal (1/4 : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/40000)] at h
    have h₀ : μ.real U / (1/10000 : ℝ) ≤ 1/4 := (div_le_iff₀ hε).2 (by
      change (μ U).toReal ≤ _
      linarith)
    exact ENNReal.ofReal_le_ofReal h₀
  have hCsmall := hCbound.trans (hToReal hGsmall)
  have hEsmall := hEbound.trans (hToReal hDsmall)
  obtain ⟨Z,hZsub,hZ,hZero⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  let B := (S ∩ Zᶜ) ∩ (C ∩ E)
  have hB : MeasurableSet B := (hS.inter hZ.compl).inter (hC.inter hE)
  have hBbound : μ Bᶜ ≤ ENNReal.ofReal (1/2 : ℝ) := by
    have hSet : Bᶜ = (Sᶜ ∪ Z) ∪ (Cᶜ ∪ Eᶜ) := by simp [B,compl_inter]
    rw [hSet]
    calc
      μ ((Sᶜ ∪ Z) ∪ (Cᶜ ∪ Eᶜ)) ≤ (μ Sᶜ+μ Z)+(μ Cᶜ+μ Eᶜ) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _ ≤ _ := by
        rw [mem_ae_iff.mp hSae,hZero,add_zero,zero_add]
        refine (add_le_add hCsmall hEsmall).trans ?_
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hBpos : 0 < μ B := by
    by_contra hn
    have hb : μ B = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    have hMass := measure_add_measure_compl (μ := μ) hB
    rw [hb,zero_add,measure_univ] at hMass
    rw [hMass] at hBbound
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBbound
    rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2)] at h
    linarith
  refine ⟨B,hB,hBpos,fun x hx => hx.1.1,fun x hx => ?_⟩
  have hPx : P x := by
    by_contra hn
    exact hx.1.2 (hZsub hn)
  exact ⟨hPx,hPrefixC x hx.2.1,hPrefixE x hx.2.2⟩

end Bugeaud

end

/- BugeaudCompletedRigidity -/
section

/- The real entropy obstruction for a compact cone probability and the
exact Hausdorff-dimension theorem of Einsiedler and Kleinbock. -/

namespace Bugeaud

open BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups

section Arithmetic

variable (p : ℕ) [Fact p.Prime]
variable [MeasurableSpace (SliceQuotient p)] [BorelSpace (SliceQuotient p)]
variable [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)]

omit [MeasurableSpace (ArithmeticHorocycleTransverse p)] [BorelSpace (ArithmeticHorocycleTransverse p)] in
private theorem realTimes_preserving
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν) (n : ℕ) :
    MeasurePreserving (fun x : SliceQuotient p => realTime p n • x) (ν : Measure _) ν :=
  realDiagonalInvariant_of_coneInvariant p ν hCone
    ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩

private theorem no_infinite_law_of_compact_cone_invariant
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1)
    (A : Set (ArithmeticHorocycleFlowbox p)) (hA : A.Countable)
    (law : SliceQuotient p → Measure ℝ) [∀ x, IsFiniteMeasureOnCompacts (law x)]
    (hGood : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), HasHorocycleWindowsOn p A x ∧
      IsAtlasHorocycleLaw p (ν : Measure (SliceQuotient p)) A x (law x))
    (hRealLaw : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (realTime p n • x) = d • (law x).map (fun r : ℝ => ((Real.exp n)⁻¹)^2*r))
    (hPadicLaw : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), ∀ n : ℕ,
      law (((1,padicDiagonal p^n) : Ambient p) • x) = law x)
    (hInf : ∀ᵐ x ∂(ν : Measure (SliceQuotient p)), law x univ = ∞)
    (C : ℕ)
    (hMax : ∀ {D : Set (SliceQuotient p)}, MeasurableSet D →
      ∀ level : ℝ≥0∞, level ≠ ∞ →
        level * (ν : Measure (SliceQuotient p)) (⋃ n : ℕ, heavyLeafEvent law (fun x =>
          (law x).restrict (leafSection (horocycleAction p) D x)) level (n+1)) ≤
            (C : ℝ≥0∞) * (ν : Measure (SliceQuotient p)) D) : False := by
  let : PolishSpace (SliceQuotient p) := sliceQuotient_polish p
  let μ : Measure (SliceQuotient p) := ν
  let S := μ.support
  obtain ⟨hS,hInv,hLawSupp⟩ := compact_diagonal_support_contains_horocycleLaw p ν hCone
    hK hνK A hA law hGood
  have hInvN (x : SliceQuotient p) (hx : x ∈ S) (n : ℕ) : realTime p n • x ∈ S :=
    hInv ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩ hx
  let w : ℝ := 1/40000
  let c : ℝ := 16*(C : ℝ)
  let ε : ℝ := w/(c+1)
  have hw : 0 < w := by norm_num [w]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hε : 0 < ε := div_pos hw (by linarith)
  obtain ⟨L,hL,hLM,hCode,hProp⟩ :=
    exists_isCompact_continuousOn_horocycleLawCode p μ A hA law hGood
      (hLawSupp.and hPadicLaw) (ENNReal.ofReal_pos.mpr hε).ne'
  let G := {x | allRadiusLeafGood law (horocycleAction p) L x}
  obtain ⟨hG,hGbound⟩ := horocycleAllRadiusGood_large p μ A hA law hGood C hMax
    hL.isClosed.measurableSet
  have hGsmall : μ Gᶜ ≤ ENNReal.ofReal w := by
    have hCast : (16 : ℝ≥0∞) * (C : ℝ≥0∞) = ENNReal.ofReal c := by
      rw [show c = 16*(C : ℝ) from rfl,ENNReal.ofReal_mul (by norm_num)]
      simp
    calc
      μ Gᶜ ≤ ENNReal.ofReal c * μ Lᶜ := hCast ▸ hGbound
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (c*ε) := (ENNReal.ofReal_mul hc).symm
      _ ≤ ENNReal.ofReal w := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [ε]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by linarith : 0 < c+1)).2
        nlinarith
  have hEval (E : Set ℝ) (hE : MeasurableSet E) : AEMeasurable (fun x => law x E) μ :=
    aemeasurable_atlasHorocycleLaw_apply p μ A hA law hGood hE
  have hLoc : ∀ᵐ x ∂μ, IsFiniteMeasureOnCompacts (law x) ∧ law x {0} = 0 ∧
      law x (Ioo (-1 : ℝ) 1) = 1 := by
    filter_upwards [hGood,hInf,ae_horocycleLaw_no_origin_atom_of_infinite p ν hCone A hA law
      hGood hRealLaw] with x hx hInfX hNoAtom
    exact ⟨hx.2.1,hNoAtom hInfX,hx.2.2.1⟩
  obtain ⟨ρ,hρ,hρ₁,hDouble⟩ := exists_horocycle_doubling_at_unit_scale μ law hEval hLoc
    (ENNReal.ofReal_pos.mpr hw)
  let D := {x | horocycleScaleDoubles (law x) ρ 1}
  have hD : NullMeasurableSet D μ := by
    apply nullMeasurableSet_lt
    · exact (ENNReal.continuous_const_mul (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).measurable.comp_aemeasurable
        (hEval _ measurableSet_Icc)
    · exact hEval _ measurableSet_Icc
  have hDsmall : μ Dᶜ ≤ ENNReal.ofReal w := by
    have hEq : Dᶜ = {x | law x (Icc (-1 : ℝ) 1) ≤ 2 * law x (Icc (-ρ) ρ)} := by
      ext x
      simp [D,horocycleScaleDoubles]
    rw [hEq]
    exact hDouble.le
  have hReal := realTimes_preserving p ν hCone
  have hPresOne : MeasurePreserving (realTimeOneAction p) μ μ := hReal 1
  have hBothTime : ∀ᵐ x ∂μ, ∀ n : ℕ,
      (∀ k : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
        law (realTime p k • (realTime p n • x)) =
          d • (law (realTime p n • x)).map (fun r : ℝ => ((Real.exp k)⁻¹)^2*r)) ∧
      (∀ k : ℕ, law (((1,padicDiagonal p^k) : Ambient p) • (realTime p n • x)) =
        law (realTime p n • x)) :=
    ae_all_iff.2 fun n => (hReal n).quasiMeasurePreserving.tendsto_ae.eventually
      (hRealLaw.and hPadicLaw)
  obtain ⟨B,hB,hBpos,hBS,hBprop⟩ :=
    exists_positive_measure_common_prefix_set μ hPresOne hS.isClosed.measurableSet
      (show S ∈ ae μ from support_mem_ae) hG hD hGsmall hDsmall _ hBothTime
  apply compact_diagonal_support_rules_out_approximate_shears p μ A law hS hInv hL
    (isCompact_roundedShearingDisplacements ρ) (zero_notMem_roundedShearingDisplacements hρ)
    hCode (fun x hx => ⟨(hProp x hx).1,(hProp x hx).2.1⟩) (fun x hx => (hProp x hx).2.2.1)
  intro O hO hOne
  apply exists_synchronized_sheared_arithmetic_pair p ν hCone law hS hInvN hB hBpos hBS hρ hρ₁
    _ (fun x hx n => ((hBprop x hx).1 n).1) (fun x hx n => ((hBprop x hx).1 n).2)
    (fun x hx => (hProp x hx).2.2.2) O hO hOne
  intro x hx
  simpa only [realTimeOne_iterate_action,G,D,Set.mem_ofPred_eq] using (hBprop x hx).2

/-- Every jointly ergodic compact cone probability has zero real entropy. -/
theorem real_entropy_zero_of_jointlyErgodic_compact_cone
    (ν : ProbabilityMeasure (SliceQuotient p)) (hCone : ConeInvariant p ν)
    (hJoint : IsJointlyErgodic (fullConeAction p) ν)
    {K : Set (SliceQuotient p)} (hK : IsCompact K) (hνK : (ν : Measure (SliceQuotient p)) K = 1) :
    measureEntropy (realTimeOneAction p) ν = 0 := by
  classical
  let μ : Measure (SliceQuotient p) := ν
  obtain ⟨R,N,B,V,hR,hCover,hWindow⟩ := exists_finite_horocycle_cover p hK
  obtain ⟨A,raw,hA,hSub,hRaw,hRawCov⟩ := exists_horocycleLaw_family_for_cone_powers p ν hCone
    hK hνK (Set.countable_range B)
  let law (x : SliceQuotient p) : Measure ℝ :=
    if IsFiniteMeasureOnCompacts (raw x) then raw x else 0
  let : ∀ x, IsFiniteMeasureOnCompacts (law x) := fun x => by
    dsimp only [law]
    split_ifs with h
    · exact h
    · infer_instance
  have hGood : ∀ᵐ x ∂μ, HasHorocycleWindowsOn p A x ∧ IsAtlasHorocycleLaw p μ A x (law x) :=
    hRaw.mono fun x hx => by rwa [show law x = raw x from if_pos hx.2.1]
  have hFiniteAt : ∀ᵐ x ∂μ, ∀ n : ℕ, IsFiniteMeasureOnCompacts (raw (realTime p n • x)) :=
    ae_all_iff.2 fun n => (realTimes_preserving p ν hCone n).quasiMeasurePreserving.tendsto_ae.eventually
      (hRaw.mono fun _ hx => hx.2.1)
  have hRealLaw : ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧
      law (realTime p n • x) = d • (law x).map (fun r : ℝ => ((Real.exp n)⁻¹)^2*r) := by
    filter_upwards [hRaw,hRawCov,hFiniteAt] with x hx hCov hFin n
    rw [show law x = raw x from if_pos hx.2.1,
      show law (realTime p n • x) = raw (realTime p n • x) from if_pos (hFin n)]
    exact hCov.1 n
  have hPadicLaw : ∀ᵐ x ∂μ, ∀ n : ℕ, law (((1,padicDiagonal p^n) : Ambient p) • x) = law x := by
    filter_upwards [hRawCov] with x hx n
    dsimp only [law]
    rw [hx.2 n]
  rcases ae_finite_or_ae_infinite_horocycleLaw_of_jointlyErgodic p ν hCone hJoint
      hK hνK A hA law hGood with hFin | hInf
  · apply real_entropy_zero_of_ae_atlasHorocycleLaw_dirac p ν hCone hK hνK A hA
    filter_upwards [hGood,hFin,ae_finite_atlasHorocycleLaw_eq_dirac p ν hCone A hA law hGood hRealLaw]
      with x hx h₁ h₂
    exact ⟨hx.1,h₂ h₁ ▸ hx.2⟩
  · obtain ⟨C,hMax⟩ := horocycleGlobalMaximal_of_cone_with_cover p ν hCone hK hνK A hA law hGood
      hR B V (fun j => hSub (mem_range_self j)) (fun j => (hWindow j).1) hCover (fun j => (hWindow j).2)
    exact (no_infinite_law_of_compact_cone_invariant p ν hCone hK hνK A hA law hGood
      hRealLaw hPadicLaw hInf C hMax).elim

end Arithmetic


end Bugeaud

end

open MeasureTheory Set
open Bugeaud BugeaudCompactTrapping BugeaudEntropyCovers BugeaudStrongApproximation
open scoped ENNReal

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3.H2 := by
  intro p hPrime K hK m b ν hν hMass
  let : MeasurableSpace (SliceQuotient p) := m
  let : BorelSpace (SliceQuotient p) := b
  let : MeasurableSpace (ArithmeticHorocycleTransverse p) := borel (ArithmeticHorocycleTransverse p)
  let : BorelSpace (ArithmeticHorocycleTransverse p) := ⟨rfl⟩
  let μ : ProbabilityMeasure (SliceQuotient p) := ν
  have hCone : ConeInvariant p μ := hν.1
  have hJoint : IsJointlyErgodic (fullConeAction p) μ := hν.2
  let step (x : SliceQuotient p) : SliceQuotient p :=
    ((Matrix.SpecialLinearGroup.diag2 (Real.exp 1)⁻¹
        (inv_ne_zero (Real.exp_ne_zero _)), 1) : Ambient p) • x
  have hStep : step = realTimeOneAction p := by
    funext x
    simp only [step, realTimeOneAction, realTime, Nat.cast_one]
  change measureEntropy step μ = 0
  rw [hStep]
  exact real_entropy_zero_of_jointlyErgodic_compact_cone p μ hCone hJoint hK hMass
