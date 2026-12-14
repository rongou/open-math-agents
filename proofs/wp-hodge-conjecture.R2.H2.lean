import OMAReductions.R_wp_hodge_conjecture_R2
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-
Registered target: the ordinary support step H2 in the Hodge reduction R2 by @matthewalbert-tech.
The four projector and algebraic-set lemmas from reduction R1 are due to @AnilAlapati.
Real quantifier elimination is adapted from Forall (Astrio), with Lean FRO benchmark
syntax and semantics. The donor NOTICE and Apache license follow the proof.
-/

namespace OMA.R_wp_hodge_conjecture_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

lemma projAlg_empty (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{(1 : MvPolynomial (Fin (n + 1)) ℂ)}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf; subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    simp only [Set.mem_empty_iff_false, false_iff, not_exists, not_and]
    intro z _ _ hall
    have h1 := hall 1 (Set.mem_singleton 1)
    simp at h1

lemma projAlg_union {n : ℕ} {A B : Set (HSpace n)}
    (hA : ProjAlg n A) (hB : ProjAlg n B) : ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push Not at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

end OMA.R_wp_hodge_conjecture_R1

-- W863LinearPlanes
/- Linear subspaces are projectively algebraic in the registered projector model.
The hyperplane-avoidance bound for a projective linear subspace is exactly its
ordinary complex vector dimension minus one, with the zero subspace allowed. -/

namespace W863LinearPlanes

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open scoped BigOperators

abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℂ

/-- The projectivization of a linear subspace, expressed using the registered map. -/
def projectivize {n : ℕ} (W : Submodule ℂ (Coordinates n)) : Set (HSpace n) :=
  {x | ∃ z : Coordinates n, z ∈ W ∧ z ≠ 0 ∧ projPt z = x}

theorem projPt_mem_iff {n : ℕ} (W : Submodule ℂ (Coordinates n))
    (z : Coordinates n) (hz : z ≠ 0) : projPt z ∈ projectivize W ↔ z ∈ W := by
  constructor
  · rintro ⟨w, hw, hw₀, he⟩
    obtain ⟨a, _, ha⟩ := (projPt_eq_iff hz hw₀).mp he.symm
    have e : z = a • w := funext ha
    exact e.symm ▸ W.smul_mem a hw
  · exact fun hw => ⟨z, hw, hz, rfl⟩

/-- Values of any linear form are its dot product with the coordinate coefficients. -/
theorem linear_expansion {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) (z : Coordinates n) :
    (∑ i, f (Pi.single i 1) * z i) = f z := by
  classical
  have h : z = ∑ i, z i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

noncomputable def equation {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i

theorem equation_homogeneous {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) :
    (equation f).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    MvPolynomial.isHomogeneous_C_mul_X _ i

theorem eval_equation {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) (z : Coordinates n) :
    MvPolynomial.eval z (equation f) = f z := by
  simpa only [equation, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    using linear_expansion f z

/-- The common zero locus of the homogeneous linear forms annihilating W. -/
theorem projAlg_projectivize {n : ℕ} (W : Submodule ℂ (Coordinates n)) :
    ProjAlg n (projectivize W) := by
  refine ⟨equation '' (W.dualAnnihilator : Set (Module.Dual ℂ (Coordinates n))), ?_, ?_⟩
  · rintro _ ⟨f, _, rfl⟩
    exact ⟨1, equation_homogeneous f⟩
  · intro x
    constructor
    · rintro ⟨z, hzW, hz, hx⟩
      refine ⟨z, hz, hx, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact (eval_equation f z).trans ((Submodule.mem_dualAnnihilator f).mp hf z hzW)
    · rintro ⟨z, hz, hx, heqs⟩
      refine ⟨z, ?_, hz, hx⟩
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W)]
      apply (Submodule.mem_dualCoannihilator z).mpr
      intro f hf
      exact (eval_equation f z).symm.trans (heqs _ ⟨f, hf, rfl⟩)

private noncomputable def rowMap {n k : ℕ} (L : Fin (k + 1) → Coordinates n) :
    Coordinates n →ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun z j := ∑ i, L j i * z i
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a z := by
    funext j
    change (∑ i, L j i * (a * z i)) = a * ∑ i, L j i * z i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem rank_le_of_small {n k : ℕ} (W : Submodule ℂ (Coordinates n))
    (h : SmallSupport n k (projectivize W)) : Module.finrank ℂ W ≤ k + 1 := by
  obtain ⟨L, hL⟩ := h.2
  let F := (rowMap L).comp W.subtype
  have inj : Function.Injective F := by
    intro u v huv
    apply sub_eq_zero.mp
    by_contra hne
    have nz : ((u - v : W) : Coordinates n) ≠ 0 := fun he => hne (Subtype.ext he)
    obtain ⟨j, hj⟩ := hL _ nz ((projPt_mem_iff W _ nz).mpr (u - v).property)
    have zero : F (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact hj (congrFun zero j)
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

theorem small_of_rank_le {n k : ℕ} (W : Submodule ℂ (Coordinates n))
    (hr : Module.finrank ℂ W ≤ k + 1) : SmallSupport n k (projectivize W) := by
  classical
  let r := Module.finrank ℂ W
  let e : W ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
  let localRow (i : Fin r) : Module.Dual ℂ W := (LinearMap.proj i).comp e.toLinearMap
  let row (j : Fin (k + 1)) : Module.Dual ℂ (Coordinates n) :=
    if h : j.val < r then Subspace.dualLift W (localRow ⟨j.val, h⟩) else 0
  refine ⟨projAlg_projectivize W, fun j i => row j (Pi.single i 1), ?_⟩
  intro z hz hzP
  let w : W := ⟨z, (projPt_mem_iff W z hz).mp hzP⟩
  have ew : e w ≠ 0 := by
    intro he
    have hw : w = 0 := e.injective (he.trans e.map_zero.symm)
    exact hz (congrArg Subtype.val hw)
  obtain ⟨i, hi⟩ : ∃ i : Fin r, e w i ≠ 0 := by
    by_contra! he
    exact ew (funext he)
  let j : Fin (k + 1) := ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  refine ⟨j, ?_⟩
  rw [linear_expansion (row j) z]
  have erow : row j = Subspace.dualLift W (localRow i) := dif_pos i.isLt
  rw [erow]
  change Subspace.dualLift W (localRow i) (w : Coordinates n) ≠ 0
  rw [Subspace.dualLift_of_subtype]
  exact hi

theorem smallSupport_iff_finrank {n k : ℕ} (W : Submodule ℂ (Coordinates n)) :
    SmallSupport n k (projectivize W) ↔ Module.finrank ℂ W ≤ k + 1 :=
  ⟨rank_le_of_small W, small_of_rank_le W⟩

end W863LinearPlanes

-- W863SegreCalculus
/- Segre coordinates and Hermitian projectors in the exact ambient types of the
registered Hodge statement. Both partial traces recover the factors. -/

namespace W863SegreCalculus

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1 W863LinearPlanes
open scoped BigOperators

def dim (a b : ℕ) := a * (b + 1) + b

theorem dim_succ (a b : ℕ) : dim a b + 1 = (a + 1) * (b + 1) := by
  unfold dim
  ring

def index (a b : ℕ) : Fin (a + 1) × Fin (b + 1) ≃ Fin (dim a b + 1) :=
  finProdFinEquiv.trans (finCongr (dim_succ a b).symm)

noncomputable def tensor {a b : ℕ} (z : Coordinates a) (w : Coordinates b) : Coordinates (dim a b) :=
  fun k => z ((index a b).symm k).1 * w ((index a b).symm k).2

theorem tensor_apply {a b : ℕ} (z : Coordinates a) (w : Coordinates b)
    (i : Fin (a + 1)) (j : Fin (b + 1)) : tensor z w (index a b (i, j)) = z i * w j := by
  simp only [tensor, Equiv.symm_apply_apply]

theorem tensor_ne_zero {a b : ℕ} {z : Coordinates a} {w : Coordinates b}
    (hz : z ≠ 0) (hw : w ≠ 0) : tensor z w ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  intro h
  apply mul_ne_zero hi hj
  exact (tensor_apply z w i j).symm.trans (congrFun h (index a b (i, j)))

noncomputable def matrixTensor {a b : ℕ} (M : HSpace a) (N : HSpace b) : HSpace (dim a b) :=
  fun p => M (((index a b).symm p.1).1, ((index a b).symm p.2).1) *
    N (((index a b).symm p.1).2, ((index a b).symm p.2).2)

theorem tensor_norm {a b : ℕ} (z : Coordinates a) (w : Coordinates b) :
    (∑ k, tensor z w k * star (tensor z w k)) =
      (∑ i, z i * star (z i)) * ∑ j, w j * star (w j) := by
  calc
    _ = ∑ p : Fin (a + 1) × Fin (b + 1),
        (z p.1 * w p.2) * star (z p.1 * w p.2) :=
      (index a b).symm.sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring

/-- The Segre product of projector matrices is exactly the projector of the tensor vector. -/
theorem projPt_tensor {a b : ℕ} (z : Coordinates a) (w : Coordinates b) :
    projPt (tensor z w) = matrixTensor (projPt z) (projPt w) := by
  funext p
  change tensor z w p.1 * star (tensor z w p.2) / (∑ k, tensor z w k * star (tensor z w k)) = _
  rw [tensor_norm]
  simp only [projPt, matrixTensor, tensor, star_mul, div_eq_mul_inv, mul_inv_rev]
  ring

noncomputable def trace {n : ℕ} (M : HSpace n) : ℂ := ∑ i, M (i, i)

theorem trace_projPt {n : ℕ} {z : Coordinates n} (hz : z ≠ 0) : trace (projPt z) = 1 := by
  unfold trace projPt
  rw [← Finset.sum_div, div_self (sum_mul_star_ne_zero hz)]

/-- Trace out the second factor. -/
noncomputable def leftTrace (a b : ℕ) (M : HSpace (dim a b)) : HSpace a :=
  fun p => ∑ j, M (index a b (p.1, j), index a b (p.2, j))

/-- Trace out the first factor. -/
noncomputable def rightTrace (a b : ℕ) (M : HSpace (dim a b)) : HSpace b :=
  fun p => ∑ i, M (index a b (i, p.1), index a b (i, p.2))

theorem leftTrace_matrixTensor {a b : ℕ} (M : HSpace a) (N : HSpace b)
    (hN : trace N = 1) : leftTrace a b (matrixTensor M N) = M := by
  funext p
  simp only [leftTrace, matrixTensor, Equiv.symm_apply_apply, ← Finset.mul_sum]
  change M p * trace N = M p
  rw [hN, mul_one]

theorem rightTrace_matrixTensor {a b : ℕ} (M : HSpace a) (N : HSpace b)
    (hM : trace M = 1) : rightTrace a b (matrixTensor M N) = N := by
  funext p
  simp only [rightTrace, matrixTensor, Equiv.symm_apply_apply, ← Finset.sum_mul]
  change trace M * N p = N p
  rw [hM, one_mul]

theorem trace_projectivize {n : ℕ} (W : Submodule ℂ (Coordinates n)) (M : projectivize W) :
    trace M.val = 1 := by
  obtain ⟨z, _, hz, hM⟩ := M.property
  exact hM ▸ trace_projPt hz

end W863SegreCalculus

-- W863SegreProduct
/- The Segre image is homeomorphic to the product, with the two partial traces
as its inverse. The argument applies to any two sets of trace-one matrices,
in particular to registered projective linear subspaces and their subsets. -/

namespace W863SegreProduct

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus

variable {a b : ℕ}

/-- The product image inside the registered ambient space. -/
def image (X : Set (HSpace a)) (Y : Set (HSpace b)) : Set (HSpace (dim a b)) :=
  {M | ∃ x ∈ X, ∃ y ∈ Y, matrixTensor x y = M}

theorem image_mono {X X' : Set (HSpace a)} {Y Y' : Set (HSpace b)}
    (hx : X ⊆ X') (hy : Y ⊆ Y') : image X Y ⊆ image X' Y' := by
  rintro _ ⟨x, hX, y, hY, rfl⟩
  exact ⟨x, hx hX, y, hy hY, rfl⟩

theorem continuous_matrixTensor :
    Continuous (fun p : HSpace a × HSpace b => matrixTensor p.1 p.2) :=
  continuous_pi fun i =>
    ((continuous_apply (((index a b).symm i.1).1, ((index a b).symm i.2).1)).comp continuous_fst).mul
      ((continuous_apply (((index a b).symm i.1).2, ((index a b).symm i.2).2)).comp continuous_snd)

theorem continuous_leftTrace : Continuous (leftTrace a b) :=
  continuous_pi fun p => continuous_finsetSum Finset.univ fun j _ =>
    continuous_apply (index a b (p.1, j), index a b (p.2, j))

theorem continuous_rightTrace : Continuous (rightTrace a b) :=
  continuous_pi fun p => continuous_finsetSum Finset.univ fun i _ =>
    continuous_apply (index a b (i, p.1), index a b (i, p.2))

variable (X : Set (HSpace a)) (Y : Set (HSpace b))

theorem traces_of_mem (hX : ∀ x ∈ X, trace x = 1) (hY : ∀ y ∈ Y, trace y = 1)
    {M : HSpace (dim a b)} (h : M ∈ image X Y) :
    leftTrace a b M ∈ X ∧ rightTrace a b M ∈ Y ∧
      matrixTensor (leftTrace a b M) (rightTrace a b M) = M := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  rw [leftTrace_matrixTensor _ _ (hY y hy), rightTrace_matrixTensor _ _ (hX x hx)]
  exact ⟨hx, hy, rfl⟩

/-- Partial traces give the inverse homeomorphism on the Segre image. -/
noncomputable def homeomorph (hX : ∀ x ∈ X, trace x = 1) (hY : ∀ y ∈ Y, trace y = 1) :
    (X × Y) ≃ₜ image X Y where
  toFun p := ⟨matrixTensor p.1.val p.2.val, p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩
  invFun M :=
    (⟨leftTrace a b M.val, (traces_of_mem X Y hX hY M.property).1⟩,
     ⟨rightTrace a b M.val, (traces_of_mem X Y hX hY M.property).2.1⟩)
  left_inv p := Prod.ext (Subtype.ext (leftTrace_matrixTensor _ _ (hY _ p.2.property)))
    (Subtype.ext (rightTrace_matrixTensor _ _ (hX _ p.1.property)))
  right_inv M := Subtype.ext (traces_of_mem X Y hX hY M.property).2.2
  continuous_toFun := (continuous_matrixTensor.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun p => ⟨p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩)
  continuous_invFun := ((continuous_leftTrace.comp continuous_subtype_val).subtype_mk
    (fun M => (traces_of_mem X Y hX hY M.property).1)).prodMk
    ((continuous_rightTrace.comp continuous_subtype_val).subtype_mk
      (fun M => (traces_of_mem X Y hX hY M.property).2.1))

noncomputable def projectiveHomeomorph (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b)) :
    (projectivize W × projectivize V) ≃ₜ image (projectivize W) (projectivize V) :=
  homeomorph _ _ (fun x hx => trace_projectivize W ⟨x, hx⟩)
    (fun y hy => trace_projectivize V ⟨y, hy⟩)

end W863SegreProduct

-- W863SegreFactors
/- A nonzero tensor belongs to the Segre cone of two specified vector spaces
exactly when all two-by-two minors vanish, its columns lie in the first space,
and its rows lie in the second. The proof constructs the factors at a nonzero
pivot entry; it includes subspaces of dimension zero. -/

namespace W863SegreFactors

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus

variable {a b : ℕ}

def entry (u : Coordinates (dim a b)) (i : Fin (a + 1)) (j : Fin (b + 1)) : ℂ :=
  u (index a b (i, j))

def col (u : Coordinates (dim a b)) (j : Fin (b + 1)) : Coordinates a := fun i => entry u i j

def row (u : Coordinates (dim a b)) (i : Fin (a + 1)) : Coordinates b := fun j => entry u i j

def rankOneEquations (u : Coordinates (dim a b)) : Prop :=
  ∀ (i i' : Fin (a + 1)) (j j' : Fin (b + 1)),
    entry u i j * entry u i' j' = entry u i j' * entry u i' j

theorem tensor_minor (z : Coordinates a) (w : Coordinates b) : rankOneEquations (tensor z w) := by
  intro i i' j j'
  simp only [entry, tensor_apply]
  ring

theorem tensor_col (z : Coordinates a) (w : Coordinates b) (j : Fin (b + 1)) :
    col (tensor z w) j = w j • z := by
  funext i
  exact (tensor_apply z w i j).trans (mul_comm _ _)

theorem tensor_row (z : Coordinates a) (w : Coordinates b) (i : Fin (a + 1)) :
    row (tensor z w) i = z i • w :=
  funext (tensor_apply z w i)

theorem exists_pivot (u : Coordinates (dim a b)) (hu : u ≠ 0) :
    ∃ (i : Fin (a + 1)) (j : Fin (b + 1)), entry u i j ≠ 0 := by
  by_contra! h
  apply hu
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (index a b).surjective k
  exact h i j

theorem factors_iff (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b))
    (u : Coordinates (dim a b)) (hu : u ≠ 0) :
    (∃ z ∈ W, z ≠ 0 ∧ ∃ w ∈ V, w ≠ 0 ∧ tensor z w = u) ↔
      rankOneEquations u ∧ (∀ j, col u j ∈ W) ∧ ∀ i, row u i ∈ V := by
  constructor
  · rintro ⟨z, hzW, _, w, hwV, _, rfl⟩
    refine ⟨tensor_minor z w, fun j => ?_, fun i => ?_⟩
    · rw [tensor_col]
      exact W.smul_mem _ hzW
    · rw [tensor_row]
      exact V.smul_mem _ hwV
  · rintro ⟨hm, hW, hV⟩
    obtain ⟨i₀, j₀, h₀⟩ := exists_pivot u hu
    let q := entry u i₀ j₀
    let z := col u j₀
    let w := q⁻¹ • row u i₀
    have hz : z ≠ 0 := fun he => h₀ (congrFun he i₀)
    have tensor_eq : tensor z w = u := by
      funext k
      obtain ⟨⟨i, j⟩, rfl⟩ := (index a b).surjective k
      rw [tensor_apply]
      change entry u i j₀ * (q⁻¹ * entry u i₀ j) = entry u i j
      calc
        _ = (entry u i j₀ * entry u i₀ j) / q := by rw [div_eq_mul_inv]; ring
        _ = _ := (div_eq_iff h₀).mpr (hm i i₀ j j₀).symm
    have hw : w ≠ 0 := by
      intro he
      apply hu
      rw [← tensor_eq, he]
      funext k
      simp [tensor]
    exact ⟨z, hW j₀, hz, w, V.smul_mem _ (hV i₀), hw, tensor_eq⟩

end W863SegreFactors

-- W863SegreEquations
/- Homogeneous equations for products of arbitrary projective linear subspaces
inside the registered Segre ambient space. Quadrics impose decomposability and
linear equations impose the column and row annihilators. -/

namespace W863SegreEquations

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus W863SegreFactors
open scoped BigOperators

variable {a b : ℕ}

abbrev PolynomialRing (a b : ℕ) := MvPolynomial (Fin (dim a b + 1)) ℂ

noncomputable def minorPoly (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) : PolynomialRing a b :=
  MvPolynomial.X (index a b (i, j)) * MvPolynomial.X (index a b (i', j')) -
    MvPolynomial.X (index a b (i, j')) * MvPolynomial.X (index a b (i', j))

noncomputable def colPoly (f : Module.Dual ℂ (Coordinates a)) (j : Fin (b + 1)) : PolynomialRing a b :=
  ∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X (index a b (i, j))

noncomputable def rowPoly (f : Module.Dual ℂ (Coordinates b)) (i : Fin (a + 1)) : PolynomialRing a b :=
  ∑ j, MvPolynomial.C (f (Pi.single j 1)) * MvPolynomial.X (index a b (i, j))

theorem minor_homogeneous (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) :
    (minorPoly i i' j j').IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
    ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))

theorem col_homogeneous (f : Module.Dual ℂ (Coordinates a)) (j : Fin (b + 1)) :
    (colPoly f j).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem row_homogeneous (f : Module.Dual ℂ (Coordinates b)) (i : Fin (a + 1)) :
    (rowPoly f i).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem eval_minor (u : Coordinates (dim a b)) (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) :
    MvPolynomial.eval u (minorPoly i i' j j') =
      entry u i j * entry u i' j' - entry u i j' * entry u i' j := by
  simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X, entry]

theorem eval_col (u : Coordinates (dim a b)) (f : Module.Dual ℂ (Coordinates a)) (j : Fin (b + 1)) :
    MvPolynomial.eval u (colPoly f j) = f (col u j) := by
  simpa only [colPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, col, entry]
    using linear_expansion f (col u j)

theorem eval_row (u : Coordinates (dim a b)) (f : Module.Dual ℂ (Coordinates b)) (i : Fin (a + 1)) :
    MvPolynomial.eval u (rowPoly f i) = f (row u i) := by
  simpa only [rowPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, row, entry]
    using linear_expansion f (row u i)

def equations (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b)) :
    Set (PolynomialRing a b) :=
  {q | (∃ i i' j j', q = minorPoly i i' j j') ∨
    (∃ f ∈ W.dualAnnihilator, ∃ j, q = colPoly f j) ∨
      ∃ g ∈ V.dualAnnihilator, ∃ i, q = rowPoly g i}

theorem eval_all_iff (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b))
    (u : Coordinates (dim a b)) :
    (∀ q ∈ equations W V, MvPolynomial.eval u q = 0) ↔
      rankOneEquations u ∧ (∀ j, col u j ∈ W) ∧ ∀ i, row u i ∈ V := by
  constructor
  · intro h
    refine ⟨fun i i' j j' => ?_, fun j => ?_, fun i => ?_⟩
    · apply sub_eq_zero.mp
      exact (eval_minor u i i' j j').symm.trans (h _ (Or.inl ⟨i, i', j, j', rfl⟩))
    · rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W)]
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro f hf
      exact (eval_col u f j).symm.trans (h _ (Or.inr (Or.inl ⟨f, hf, j, rfl⟩)))
    · rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V)]
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro f hf
      exact (eval_row u f i).symm.trans (h _ (Or.inr (Or.inr ⟨f, hf, i, rfl⟩)))
  · rintro ⟨hm, hw, hv⟩ q (⟨i, i', j, j', rfl⟩ | ⟨f, hf, j, rfl⟩ | ⟨f, hf, i, rfl⟩)
    · exact (eval_minor u i i' j j').trans (sub_eq_zero.mpr (hm i i' j j'))
    · exact (eval_col u f j).trans ((Submodule.mem_dualAnnihilator f).mp hf _ (hw j))
    · exact (eval_row u f i).trans ((Submodule.mem_dualAnnihilator f).mp hf _ (hv i))

/-- The Segre product of any two projective linear subspaces is projectively algebraic. -/
theorem projAlg_image (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b)) :
    ProjAlg (dim a b) (W863SegreProduct.image (projectivize W) (projectivize V)) := by
  refine ⟨equations W V, ?_, ?_⟩
  · rintro q (⟨i, i', j, j', rfl⟩ | ⟨f, _, j, rfl⟩ | ⟨f, _, i, rfl⟩)
    · exact ⟨2, minor_homogeneous i i' j j'⟩
    · exact ⟨1, col_homogeneous f j⟩
    · exact ⟨1, row_homogeneous f i⟩
  · intro M
    constructor
    · rintro ⟨x, ⟨z, hzW, hz, hx⟩, y, ⟨w, hwV, hw, hy⟩, hM⟩
      subst x
      subst y
      refine ⟨tensor z w, tensor_ne_zero hz hw, (projPt_tensor z w).trans hM, ?_⟩
      exact (eval_all_iff W V _).mpr
        ((factors_iff W V _ (tensor_ne_zero hz hw)).mp ⟨z, hzW, hz, w, hwV, hw, rfl⟩)
    · rintro ⟨u, hu, hM, hE⟩
      obtain ⟨z, hzW, hz, w, hwV, hw, he⟩ :=
        (factors_iff W V u hu).mpr ((eval_all_iff W V u).mp hE)
      refine ⟨projPt z, ⟨z, hzW, hz, rfl⟩, projPt w, ⟨w, hwV, hw, rfl⟩, ?_⟩
      exact (projPt_tensor z w).symm.trans ((congrArg projPt he).trans hM)

end W863SegreEquations

-- W863SegreAvoidance
/- An explicit family of s+t+1 linear forms detects each nonzero Segre tensor
if s+1 forms and t+1 forms detect its respective factors. The coefficient of
the product of the two first nonzero evaluations cannot cancel. -/

namespace W863SegreAvoidance

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863SegreCalculus W863SegreProduct
open scoped BigOperators

noncomputable def dot {n : ℕ} (l z : Coordinates n) : ℂ := ∑ i, l i * z i

theorem dot_eq_sum {n : ℕ} (l z : Coordinates n) : dot l z = ∑ i, l i * z i := rfl

theorem dot_tensor {a b : ℕ} (l z : Coordinates a) (m w : Coordinates b) :
    dot (tensor l m) (tensor z w) = dot l z * dot m w := by
  calc
    _ = ∑ p : Fin (a + 1) × Fin (b + 1), (l p.1 * m p.2) * (z p.1 * w p.2) :=
      (index a b).symm.sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type, dot_eq_sum, dot_eq_sum, Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem dot_sum {n : ℕ} {ι : Type*} (S : Finset ι) (L : ι → Coordinates n) (z : Coordinates n) :
    dot (∑ p ∈ S, L p) z = ∑ p ∈ S, dot (L p) z := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem dot_scaled {n : ℕ} (l u v : Coordinates n) (α : ℂ)
    (h : ∀ i, u i = α * v i) : dot l u = α * dot l v := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (fun x => l i * x) (h i)).trans (mul_left_comm _ _ _)

theorem exists_first {n : ℕ} (x : Coordinates n) (hn : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ h, h < i → x h = 0 := by
  classical
  let S := Finset.univ.filter (fun i => x i ≠ 0)
  obtain ⟨j, hj⟩ := hn
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, ?_⟩
  intro h hh
  by_contra hz
  exact (not_le_of_gt hh) (S.min'_le h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))

noncomputable def mixedRow {a b s t : ℕ} (L : Fin (s + 1) → Coordinates a)
    (R : Fin (t + 1) → Coordinates b) (d : ℕ) : Coordinates (dim a b) :=
  ∑ p ∈ (Finset.univ.filter fun p : Fin (s + 1) × Fin (t + 1) => p.1.val + p.2.val = d),
    tensor (L p.1) (R p.2)

/-- All terms except the pivot pair vanish in the lowest possibly nonzero convolution row. -/
theorem lowest_row {a b s t : ℕ} (L : Fin (s + 1) → Coordinates a)
    (R : Fin (t + 1) → Coordinates b) (z : Coordinates a) (w : Coordinates b)
    (i : Fin (s + 1)) (j : Fin (t + 1))
    (hi : ∀ h, h < i → dot (L h) z = 0) (hj : ∀ h, h < j → dot (R h) w = 0) :
    dot (mixedRow L R (i.val + j.val)) (tensor z w) = dot (L i) z * dot (R j) w := by
  classical
  rw [mixedRow, dot_sum]
  simp_rw [dot_tensor]
  apply Finset.sum_eq_single (i, j)
  · rintro ⟨p, q⟩ hp hne
    have he := (Finset.mem_filter.mp hp).2
    change p.val + q.val = i.val + j.val at he
    by_cases hpi : p < i
    · rw [hi p hpi, zero_mul]
    · have hqj : q < j := by
        by_contra hq
        have ep : p = i := Fin.ext (by omega)
        have eq : q = j := Fin.ext (by omega)
        exact hne (Prod.ext ep eq)
      rw [hj q hqj, mul_zero]
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

/-- The pulled back detection rows, convolved to s+t+1 rows, witness the registered
hyperplane avoidance for the Segre image. Algebraicity of the image is supplied
separately, so this works for any factors for which it has been proved. -/
theorem small_image {a b s t : ℕ} {X : Set (HSpace a)} {Y : Set (HSpace b)}
    (hX : SmallSupport a s X) (hY : SmallSupport b t Y)
    (hAlg : ProjAlg (dim a b) (image X Y)) :
    SmallSupport (dim a b) (s + t) (image X Y) := by
  obtain ⟨LX, hLX⟩ := hX.2
  obtain ⟨LY, hLY⟩ := hY.2
  refine ⟨hAlg, fun d => mixedRow LX LY d.val, ?_⟩
  intro u hu huI
  obtain ⟨x, hx, y, hy, he⟩ := huI
  obtain ⟨_, _, EX⟩ := hX.1
  obtain ⟨_, _, EY⟩ := hY.1
  obtain ⟨z, hz, hzx, _⟩ := (EX x).mp hx
  obtain ⟨w, hw, hwy, _⟩ := (EY y).mp hy
  subst x
  subst y
  have hproj : projPt u = projPt (tensor z w) := he.symm.trans (projPt_tensor z w).symm
  obtain ⟨α, hα, hscale⟩ := (projPt_eq_iff hu (tensor_ne_zero hz hw)).mp hproj
  obtain ⟨i, hi, hi₀⟩ := exists_first (fun k => dot (LX k) z) (hLX z hz hx)
  obtain ⟨j, hj, hj₀⟩ := exists_first (fun k => dot (LY k) w) (hLY w hw hy)
  refine ⟨⟨i.val + j.val, by have h₁ := i.isLt; have h₂ := j.isLt; omega⟩, ?_⟩
  change dot (mixedRow LX LY (i.val + j.val)) u ≠ 0
  rw [dot_scaled _ _ _ α hscale, lowest_row LX LY z w i j hi₀ hj₀]
  exact mul_ne_zero hα (mul_ne_zero hi hj)

/-- Projective products of arbitrary linear spaces of ranks at most s+1 and t+1
have small support of parameter s+t in the registered ambient space. -/
theorem small_linear_product {a b s t : ℕ} (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b))
    (hW : Module.finrank ℂ W ≤ s + 1) (hV : Module.finrank ℂ V ≤ t + 1) :
    SmallSupport (dim a b) (s + t) (image (projectivize W) (projectivize V)) :=
  small_image (small_of_rank_le W hW) (small_of_rank_le V hV) (W863SegreEquations.projAlg_image W V)

end W863SegreAvoidance

-- W863SegreClosed
/- The Segre product preserves the registered projectively algebraic sets and
adds bounds on the dimensions of arbitrary algebraic supports. A homogeneous
equation on the first factor is imposed on every column, and an equation on
the second factor on every row. Vanishing still makes sense on a zero row or
column, including for equations of degree zero. -/

namespace W863SegreClosed

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus
open W863SegreFactors W863SegreEquations W863SegreProduct
open scoped BigOperators

variable {a b : ℕ}

/-- Evaluation of a homogeneous form is equivariant for scalar multiplication,
also at the zero scalar and in degree zero. -/
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

noncomputable def columnEquation (j : Fin (b + 1)) (p : MvPolynomial (Fin (a + 1)) ℂ) :
    PolynomialRing a b := MvPolynomial.rename (fun i => index a b (i, j)) p

noncomputable def rowEquation (i : Fin (a + 1)) (p : MvPolynomial (Fin (b + 1)) ℂ) :
    PolynomialRing a b := MvPolynomial.rename (fun j => index a b (i, j)) p

theorem eval_column (u : Coordinates (dim a b)) (j : Fin (b + 1))
    (p : MvPolynomial (Fin (a + 1)) ℂ) :
    MvPolynomial.eval u (columnEquation j p) = MvPolynomial.eval (col u j) p :=
  MvPolynomial.eval_rename _ _ _

theorem eval_rowEquation (u : Coordinates (dim a b)) (i : Fin (a + 1))
    (p : MvPolynomial (Fin (b + 1)) ℂ) :
    MvPolynomial.eval u (rowEquation i p) = MvPolynomial.eval (row u i) p :=
  MvPolynomial.eval_rename _ _ _

def productEquations (A : Set (MvPolynomial (Fin (a + 1)) ℂ))
    (B : Set (MvPolynomial (Fin (b + 1)) ℂ)) : Set (PolynomialRing a b) :=
  {q | (∃ i i' j j', q = minorPoly i i' j j') ∨
    (∃ p ∈ A, ∃ j, q = columnEquation j p) ∨ ∃ p ∈ B, ∃ i, q = rowEquation i p}

/-- Arbitrary projectively algebraic sets have projectively algebraic Segre image. -/
theorem projAlg_product {X : Set (HSpace a)} {Y : Set (HSpace b)}
    (hX : ProjAlg a X) (hY : ProjAlg b Y) : ProjAlg (dim a b) (image X Y) := by
  obtain ⟨A, hA, sA⟩ := hX
  obtain ⟨B, hB, sB⟩ := hY
  refine ⟨productEquations A B, ?_, ?_⟩
  · rintro q (⟨i, i', j, j', rfl⟩ | ⟨p, hp, j, rfl⟩ | ⟨p, hp, i, rfl⟩)
    · exact ⟨2, minor_homogeneous i i' j j'⟩
    · obtain ⟨d, hd⟩ := hA p hp
      exact ⟨d, hd.rename_isHomogeneous⟩
    · obtain ⟨d, hd⟩ := hB p hp
      exact ⟨d, hd.rename_isHomogeneous⟩
  · intro M
    constructor
    · rintro ⟨x, hx, y, hy, hM⟩
      obtain ⟨z, hz, rfl, hAz⟩ := (sA x).mp hx
      obtain ⟨w, hw, rfl, hBw⟩ := (sB y).mp hy
      refine ⟨tensor z w, tensor_ne_zero hz hw, (projPt_tensor z w).trans hM, ?_⟩
      rintro q (⟨i, i', j, j', rfl⟩ | ⟨p, hp, j, rfl⟩ | ⟨p, hp, i, rfl⟩)
      · exact (eval_minor _ i i' j j').trans (sub_eq_zero.mpr (tensor_minor z w i i' j j'))
      · obtain ⟨d, hd⟩ := hA p hp
        rw [eval_column, tensor_col, eval_smul hd, hAz p hp, mul_zero]
      · obtain ⟨d, hd⟩ := hB p hp
        rw [eval_rowEquation, tensor_row, eval_smul hd, hBw p hp, mul_zero]
    · rintro ⟨u, hu, hM, hE⟩
      have hm : rankOneEquations u := by
        intro i i' j j'
        exact sub_eq_zero.mp ((eval_minor u i i' j j').symm.trans
          (hE _ (Or.inl ⟨i, i', j, j', rfl⟩)))
      obtain ⟨z, _, hz, w, _, hw, rfl⟩ := (factors_iff ⊤ ⊤ u hu).mpr
        ⟨hm, fun _ => by trivial, fun _ => by trivial⟩
      obtain ⟨i, j, hn⟩ := exists_pivot (tensor z w) (tensor_ne_zero hz hw)
      have hzw : z i * w j ≠ 0 := by simpa only [entry, tensor_apply] using hn
      have hzi : z i ≠ 0 := fun h => hzw (by rw [h, zero_mul])
      have hwj : w j ≠ 0 := fun h => hzw (by rw [h, mul_zero])
      refine ⟨projPt z, (sA _).mpr ⟨z, hz, rfl, ?_⟩,
        projPt w, (sB _).mpr ⟨w, hw, rfl, ?_⟩, (projPt_tensor z w).symm.trans hM⟩
      · intro p hp
        obtain ⟨d, hd⟩ := hA p hp
        have hc := hE _ (Or.inr (Or.inl ⟨p, hp, j, rfl⟩))
        rw [eval_column, tensor_col, eval_smul hd] at hc
        exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero d hwj)
      · intro p hp
        obtain ⟨d, hd⟩ := hB p hp
        have hr := hE _ (Or.inr (Or.inr ⟨p, hp, i, rfl⟩))
        rw [eval_rowEquation, tensor_row, eval_smul hd] at hr
        exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero d hzi)

/-- No linearity assumption on either support is required. -/
theorem smallSupport_product {s t : ℕ} {X : Set (HSpace a)} {Y : Set (HSpace b)}
    (hX : SmallSupport a s X) (hY : SmallSupport b t Y) :
    SmallSupport (dim a b) (s + t) (image X Y) :=
  W863SegreAvoidance.small_image hX hY (projAlg_product hX.1 hY.1)

end W863SegreClosed

-- W863Macaulay
/- Finite homogeneous spanning certificates for the registered projective hyperplane test. -/

namespace W863Macaulay

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

abbrev Poly (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ
abbrev Parameters (n k : ℕ) := (Fin (k + 1) × Fin (n + 1)) → ℂ
abbrev DegreeIndex (n D : ℕ) := {a : Fin (n + 1) →₀ ℕ // a.degree = D}

instance degreeIndexFinite (n D : ℕ) : Finite (DegreeIndex n D) :=
  (Finsupp.finite_of_degree_eq (σ := Fin (n + 1)) D).to_subtype

noncomputable def linearForm {n : ℕ} (v : Fin (n + 1) → ℂ) : Poly n :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

theorem eval_linearForm {n : ℕ} (v z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (linearForm v) = ∑ i, v i * z i := by
  simp [linearForm]

theorem linearForm_homogeneous {n : ℕ} (v : Fin (n + 1) → ℂ) :
    (linearForm v).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (v i) i

noncomputable def augmentedIdeal {n k : ℕ} (P : Set (Poly n)) (u : Parameters n k) :
    Ideal (Poly n) :=
  Ideal.span (P ∪ Set.range (fun j => linearForm (fun i => u (j, i))))

/-- The strong Nullstellensatz puts a common power of the irrelevant ideal in the ideal
generated by the given equations and the selected hyperplanes. -/
theorem irrelevant_power {n k : ℕ} (P : Set (Poly n)) (Y : Set (HSpace n))
    (u : Parameters n k)
    (defines : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 →
      (∀ f ∈ P, MvPolynomial.eval z f = 0) → projPt z ∈ Y)
    (good : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, u (j, i) * z i) ≠ 0) :
    ∃ D : ℕ, MvPolynomial.idealOfVars (Fin (n + 1)) ℂ ^ D ≤ augmentedIdeal P u := by
  let I := augmentedIdeal P u
  have origin : MvPolynomial.zeroLocus ℂ I ⊆ {0} := by
    intro z hz
    change z ∈ MvPolynomial.zeroLocus ℂ (augmentedIdeal P u) at hz
    rw [augmentedIdeal, MvPolynomial.zeroLocus_span] at hz
    by_contra outside
    have hn : z ≠ 0 := fun eq => outside (Set.mem_singleton_iff.mpr eq)
    have hy := defines z hn (fun f hf => hz f (Or.inl hf))
    obtain ⟨j, hj⟩ := good z hn hy
    have zero := hz (linearForm (fun i => u (j, i))) (Or.inr ⟨j, rfl⟩)
    exact hj ((eval_linearForm _ z).symm.trans zero)
  have radical : MvPolynomial.idealOfVars (Fin (n + 1)) ℂ ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
    intro z hz
    have eq : z = 0 := Set.mem_singleton_iff.mp (origin hz)
    exact (MvPolynomial.aeval_X z i).trans (by simpa only [Pi.zero_apply] using congrFun eq i)
  exact Ideal.exists_pow_le_of_le_radical_of_fg radical (MvPolynomial.idealOfVars_fg _ _)

/-- A column records its fixed homogeneous multiplier and its total degree. The multiplier
and its coefficients stay fixed as the hyperplane coefficients vary. -/
inductive Column {n : ℕ} (P : Set (Poly n)) (k D : ℕ)
  | equation (g m : Poly n) (hg : g ∈ P) (dg dm : ℕ)
      (hhg : g.IsHomogeneous dg) (hhm : m.IsHomogeneous dm) (degree : dm + dg = D)
  | plane (j : Fin (k + 1)) (m : Poly n) (dm : ℕ)
      (hhm : m.IsHomogeneous dm) (degree : dm + 1 = D)

noncomputable def columnValue {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k) :
    Column P k D → Poly n
  | .equation g m _ _ _ _ _ _ => m * g
  | .plane j m _ _ _ => m * linearForm (fun i => u (j, i))

theorem columnValue_homogeneous {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (c : Column P k D) : (columnValue u c).IsHomogeneous D := by
  cases c with
  | equation g m hg dg dm hhg hhm degree =>
    change (m * g).IsHomogeneous D
    exact degree ▸ hhm.mul hhg
  | plane j m dm hhm degree =>
    change (m * linearForm (fun i => u (j, i))).IsHomogeneous D
    exact degree ▸ hhm.mul (linearForm_homogeneous _)

theorem eval_columnValue_zero {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (z : Fin (n + 1) → ℂ) (hP : ∀ g ∈ P, MvPolynomial.eval z g = 0)
    (hL : ∀ j, (∑ i, u (j, i) * z i) = 0) (c : Column P k D) :
    MvPolynomial.eval z (columnValue u c) = 0 := by
  cases c with
  | equation g m hg dg dm hhg hhm degree =>
    change MvPolynomial.eval z (m * g) = 0
    rw [map_mul, hP g hg, mul_zero]
  | plane j m dm hhm degree =>
    change MvPolynomial.eval z (m * linearForm (fun i => u (j, i))) = 0
    rw [map_mul, eval_linearForm, hL, mul_zero]

/-- Projection of the entire augmented ideal to degree D lands in the span of the
degree-D columns. The original family of projective equations can be infinite. -/
theorem homogeneousComponent_mem_span {n k : ℕ} (P : Set (Poly n)) (u : Parameters n k)
    (hom : ∀ g ∈ P, ∃ d, g.IsHomogeneous d) (D : ℕ) (p : Poly n)
    (hp : p ∈ augmentedIdeal P u) :
    MvPolynomial.homogeneousComponent D p ∈
      Submodule.span ℂ (Set.range (columnValue u : Column P k D → Poly n)) := by
  classical
  let S := Submodule.span ℂ (Set.range (columnValue u : Column P k D → Poly n))
  let gens := P ∪ Set.range (fun j => linearForm (fun i => u (j, i)))
  have generator (g : Poly n) (hg : g ∈ gens) :
      ∃ d, g.IsHomogeneous d ∧ ∀ (m : Poly n) e, m.IsHomogeneous e → e + d = D → m * g ∈ S := by
    rcases hg with hg | ⟨j, rfl⟩
    · obtain ⟨d, hd⟩ := hom g hg
      refine ⟨d, hd, fun m e hm he => Submodule.subset_span ?_⟩
      exact ⟨.equation g m hg d e hd hm he, rfl⟩
    · refine ⟨1, linearForm_homogeneous _, fun m e hm he => Submodule.subset_span ?_⟩
      exact ⟨.plane j m e hm he, rfl⟩
  have product (g : Poly n) (hg : g ∈ gens) (a : Poly n) :
      MvPolynomial.homogeneousComponent D (a * g) ∈ S := by
    obtain ⟨d, hd, row⟩ := generator g hg
    have decompose : a * g = ∑ i ∈ Finset.range (a.totalDegree + 1),
        MvPolynomial.homogeneousComponent i a * g := by
      rw [← Finset.sum_mul, MvPolynomial.sum_homogeneousComponent]
    rw [decompose, map_sum]
    apply S.sum_mem
    intro i hi
    have hm := MvPolynomial.homogeneousComponent_isHomogeneous i a
    rw [MvPolynomial.homogeneousComponent_of_mem (hm.mul hd)]
    split_ifs with eq
    · exact row _ i hm eq.symm
    · exact S.zero_mem
  let K : Ideal (Poly n) :=
    { carrier := {f | ∀ a : Poly n, MvPolynomial.homogeneousComponent D (a * f) ∈ S}
      zero_mem' := by
        intro a
        rw [mul_zero, map_zero]
        exact S.zero_mem
      add_mem' := by
        intro f g hf hg a
        rw [mul_add, map_add]
        exact S.add_mem (hf a) (hg a)
      smul_mem' := by
        intro r f hf a
        change MvPolynomial.homogeneousComponent D (a * (r * f)) ∈ S
        rw [← mul_assoc]
        exact hf (a * r) }
  have sub : augmentedIdeal P u ≤ K := by
    apply Ideal.span_le.mpr
    intro g hg
    exact product g hg
  have final : MvPolynomial.homogeneousComponent D (1 * p) ∈ S := sub hp 1
  simpa only [one_mul] using final

/-- Every monomial of the chosen degree has a finitely supported expression in fixed
columns at a good tuple. There are finitely many such rows. -/
theorem spanning_at_good {n k : ℕ} (P : Set (Poly n)) (Y : Set (HSpace n))
    (u : Parameters n k) (hom : ∀ g ∈ P, ∃ d, g.IsHomogeneous d)
    (defines : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 →
      (∀ f ∈ P, MvPolynomial.eval z f = 0) → projPt z ∈ Y)
    (good : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, u (j, i) * z i) ≠ 0) :
    ∃ D : ℕ, ∀ r : DegreeIndex n D, ∃ w : Column P k D →₀ ℂ,
      Finsupp.linearCombination ℂ (columnValue u) w = MvPolynomial.monomial r.val 1 := by
  obtain ⟨D, hD⟩ := irrelevant_power P Y u defines good
  refine ⟨D, fun r => ?_⟩
  have inIdeal : MvPolynomial.monomial r.val (1 : ℂ) ∈ augmentedIdeal P u :=
    hD ((MvPolynomial.monomial_mem_pow_idealOfVars_iff D r.val one_ne_zero).mpr r.property.ge)
  have sp := homogeneousComponent_mem_span P u hom D _ inIdeal
  rw [MvPolynomial.homogeneousComponent_eq_self
    (MvPolynomial.isHomogeneous_monomial (1 : ℂ) r.property), ← Finsupp.range_linearCombination] at sp
  exact sp

end W863Macaulay

-- W863ConeLines
/- A surviving nonzero homogeneous point gives a prime strictly below the
vertex in the coordinate ring. The prime is the kernel of restriction to
the line t ↦ t z. The evaluations at t=0 and t=1 certify containment and
strictness, including when the original homogeneous equations have degree zero. -/

namespace W863ConeLines

open W863Macaulay W863LinearPlanes
open scoped BigOperators

variable {n : ℕ}

noncomputable def restrictLine (z : Coordinates n) : Poly n →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))

theorem eval_line (z : Coordinates n) (t : ℂ) (f : Poly n) :
    (restrictLine z f).eval t = MvPolynomial.eval (t • z) f := by
  change Polynomial.aeval t (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)) f) =
    MvPolynomial.aeval (t • z) f
  have values : (fun i : Fin (n+1) => Polynomial.aeval t (Polynomial.X * Polynomial.C (z i))) = t • z := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [MvPolynomial.comp_aeval_apply, values]

theorem line_zero_of_homogeneous {f : Poly n} {d : ℕ} (hf : f.IsHomogeneous d)
    {z : Coordinates n} (hz : MvPolynomial.eval z f = 0) : restrictLine z f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_line, W863SegreClosed.eval_smul hf, hz, mul_zero, Polynomial.eval_zero]

theorem span_on_line (P : Set (Poly n)) (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (z : Coordinates n) (hz : ∀ f ∈ P, MvPolynomial.eval z f = 0) :
    Ideal.span P ≤ RingHom.ker (restrictLine z) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  exact line_zero_of_homogeneous hd (hz f hf)

noncomputable def linePrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) : Ideal (Poly n ⧸ I) :=
  RingHom.ker (Ideal.Quotient.lift I (restrictLine z).toRingHom (fun _ hf => along hf))

theorem linePrime_isPrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) : (linePrime I z along).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_linePrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) (f : Poly n) :
    Ideal.Quotient.mk I f ∈ linePrime I z along ↔ restrictLine z f = 0 := Iff.rfl

/-- A coordinate that does not vanish at z is in the vertex and outside the
line prime. Every polynomial in the line prime vanishes at the origin. -/
theorem linePrime_lt (I : Ideal (Poly n)) (z : Coordinates n) (nz : z ≠ 0)
    (along : I ≤ RingHom.ker (restrictLine z)) (m : Ideal (Poly n ⧸ I))
    (vertex : ∀ f : Poly n, Ideal.Quotient.mk I f ∈ m ↔ MvPolynomial.eval 0 f = 0) :
    linePrime I z along < m := by
  apply lt_of_le_of_ne
  · intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (vertex f).mpr
    have zero := (mk_mem_linePrime I z along f).mp hy
    simpa only [zero_smul, zero, Polynomial.eval_zero] using (eval_line z 0 f).symm
  · intro eq
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have atVertex : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ m :=
      (vertex _).mpr (by simp)
    have zero := (mk_mem_linePrime I z along (MvPolynomial.X i)).mp (eq.symm ▸ atVertex)
    apply hi
    simpa only [one_smul, MvPolynomial.eval_X, zero, Polynomial.eval_zero]
      using (eval_line z 1 (MvPolynomial.X i)).symm

/-- A linear row annihilating z vanishes on the whole line, so its residue
class belongs to the line prime. -/
theorem row_mem_linePrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) (v : Coordinates n)
    (h : ∑ i, v i * z i = 0) : Ideal.Quotient.mk I (linearForm v) ∈ linePrime I z along :=
  (mk_mem_linePrime I z along _).mpr (line_zero_of_homogeneous (linearForm_homogeneous v)
    ((eval_linearForm v z).trans h))

end W863ConeLines

-- W863ConeVertex
/- The vertex of an affine complex cone. When k+1 polynomial functions
vanishing at the vertex cut out only that point, Krull's height theorem
bounds the height of its ideal in the coordinate ring by k+1. -/
namespace W863ConeVertex

abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

variable {n k : ℕ}

noncomputable def vertex (I : Ideal (Poly n)) : Ideal (Poly n ⧸ I) :=
  (MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)

theorem vertex_eq_span (I : Ideal (Poly n)) : vertex I =
    Ideal.span (Set.range fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  rw [vertex, MvPolynomial.idealOfVars, Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem idealOfVars_eq_ker (n : ℕ) : MvPolynomial.idealOfVars (Fin (n+1)) ℂ =
    RingHom.ker (MvPolynomial.eval (0 : Fin (n+1) → ℂ)) := by
  ext f
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ MvPolynomial.eval 0 f = 0
  have degree := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at degree
  rw [degree, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have eqn := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa only [eqn] using h

noncomputable def originMap (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (Poly n ⧸ I) →+* ℂ :=
  Ideal.Quotient.lift I (MvPolynomial.eval 0) origin

theorem vertex_eq_ker (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    vertex I = RingHom.ker (originMap I origin) := by
  rw [vertex, idealOfVars_eq_ker, originMap]
  exact (Ideal.ker_quotient_lift (I := I) (MvPolynomial.eval (0 : Fin (n+1) → ℂ))
    (fun {_} hf => origin _ hf)).symm

theorem vertex_mk_mem_iff (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) (f : Poly n) :
    Ideal.Quotient.mk I f ∈ vertex I ↔ MvPolynomial.eval 0 f = 0 := by
  simp only [vertex_eq_ker I origin, RingHom.mem_ker, originMap, Ideal.Quotient.lift_mk]

theorem vertex_prime (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (vertex I).IsPrime := by
  rw [vertex_eq_ker I origin]
  exact RingHom.ker_isPrime _

/-- Nullstellensatz gives a positive-power certificate for each coordinate
up to the harmless case of exponent zero. Passing to the quotient makes
the vertex a minimal prime above the finite family of detectors. -/
theorem height_le (I : Ideal (Poly n)) (Q : Fin (k+1) → Poly n)
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0)
    (q0 : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (cuts : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) →
      (∀ i, MvPolynomial.eval z (Q i) = 0) → z = 0) :
    (vertex I).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  let A : Ideal (Poly n) := I ⊔ Ideal.span (Set.range Q)
  have old_le : I ≤ A := le_sup_left
  have detectors_le : Ideal.span (Set.range Q) ≤ A := le_sup_right
  have power (i : Fin (n+1)) : ∃ N : ℕ, (MvPolynomial.X i : Poly n)^N ∈ A := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A]
    intro z hz
    have zero := cuts z (fun f hf => hz f (old_le hf))
      (fun j => hz (Q j) (detectors_le (Ideal.subset_span ⟨j,rfl⟩)))
    exact (MvPolynomial.aeval_X z i).trans (congrFun zero i)
  let s : Finset (Poly n ⧸ I) := Finset.univ.image fun j => Ideal.Quotient.mk I (Q j)
  let J : Ideal (Poly n ⧸ I) := Ideal.span (s : Set (Poly n ⧸ I))
  have generator (i : Fin (k+1)) : Ideal.Quotient.mk I (Q i) ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have maps : A ≤ J.comap (Ideal.Quotient.mk I) := by
    apply sup_le
    · intro f hf
      change Ideal.Quotient.mk I f ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact J.zero_mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact generator i
  have Jm : J ≤ vertex I := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertex_mk_mem_iff I origin (Q i)).mpr (q0 i)
  have below (p : Ideal (Poly n ⧸ I)) (prime : p.IsPrime) (Jp : J ≤ p) : vertex I ≤ p := by
    rw [vertex_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := power i
    apply prime.mem_of_pow_mem N
    have inJ : Ideal.Quotient.mk I ((MvPolynomial.X i : Poly n)^N) ∈ J := maps hN
    exact Jp (by simpa only [map_pow] using inJ)
  have minPrime : vertex I ∈ J.minimalPrimes :=
    ⟨⟨vertex_prime I origin, Jm⟩, fun p h _ => below p h.1 h.2⟩
  have byHeight : (vertex I).height ≤ (s.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset minPrime
  have count : s.card ≤ k+1 := calc
    _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
    _ = _ := Finset.card_fin _
  exact byHeight.trans (by exact_mod_cast count)

end W863ConeVertex

-- W863LinearSections
/- Linear sections of an ideal of finite height over an infinite field.
At each step one avoids the finitely many minimal primes of the preceding
sections lying strictly below the distinguished prime. -/
namespace W863LinearSections

variable {K R V : Type*} [Field K] [Infinite K] [CommRing R] [IsNoetherianRing R]
variable [Algebra K R] [AddCommGroup V] [Module K V]

/-- After r linear sections, every prime strictly below m containing their
values has height at least r. No dimension hypothesis on V is necessary. -/
theorem height_after_sections (F : V →ₗ[K] R) (m : Ideal R)
    (span : Ideal.span (Set.range F) = m) (r : ℕ) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m →
      (∀ i, F (v i) ∈ p) → (r : ℕ∞) ≤ p.height := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0, fun _ _ _ _ => zero_le⟩
  | succ r ih =>
    obtain ⟨v, previous⟩ := ih
    let J : Ideal R := Ideal.span (Set.range fun i => F (v i))
    let S : Set (Ideal R) := {p | p ∈ J.minimalPrimes ∧ p < m}
    have finite : S.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset fun _ hp => hp.1
    let : Fintype S := finite.fintype
    let bad (p : S) : Submodule K V := (p.val.restrictScalars K).comap F
    have proper (p : S) : bad p ≠ ⊤ := by
      intro eqn
      apply (not_le_of_gt p.property.2)
      rw [← span]
      apply Ideal.span_le.mpr
      rintro _ ⟨w, rfl⟩
      change w ∈ bad p
      rw [eqn]
      exact Submodule.mem_top
    obtain ⟨a, avoids⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
    let w : Fin (r+1) → V := Fin.cons a v
    refine ⟨w, ?_⟩
    intro q hq qm contains
    let : q.IsPrime := hq
    have old (i : Fin r) : F (v i) ∈ q := by
      simpa only [w, Fin.cons_succ] using contains i.succ
    have fresh : F a ∈ q := by simpa only [w, Fin.cons_zero] using contains 0
    have Jq : J ≤ q := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact old i
    obtain ⟨p, hp, pq⟩ := Ideal.exists_minimalPrimes_le Jq
    let : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
    have pm : p < m := lt_of_le_of_lt pq qm
    have outside : F a ∉ p := avoids ⟨p, hp, pm⟩
    have strict : p < q := lt_of_le_of_ne pq fun e => outside (e.symm ▸ fresh)
    have before : (r : ℕ∞) ≤ p.height :=
      previous p (Ideal.IsMinimalPrime.isPrime hp) pm
        (fun i => Ideal.IsMinimalPrime.le hp (Ideal.subset_span ⟨i, rfl⟩))
    simpa only [Nat.cast_succ] using
      (add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)

/-- If m has height at most r, r linear sections jointly exclude every
strictly smaller prime. The selected sections are elements of the original
coefficient space and can therefore be used as actual coordinate rows. -/
theorem exists_sections (F : V →ₗ[K] R) (m : Ideal R) (hm : m.IsPrime)
    (span : Ideal.span (Set.range F) = m) (r : ℕ) (height : m.height ≤ (r : ℕ∞)) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m → ∃ i, F (v i) ∉ p := by
  classical
  let : m.IsPrime := hm
  obtain ⟨v, grows⟩ := height_after_sections F m span r
  refine ⟨v, ?_⟩
  intro p hp pm
  let : p.IsPrime := hp
  by_contra! all
  have before := grows p hp pm all
  have impossible : (r : ℕ∞) + 1 ≤ (r : ℕ∞) :=
    ((add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime pm)).trans height
  have rising : (r : ℕ∞) < (r : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self r
  exact (not_le_of_gt rising) impossible

end W863LinearSections

-- W863HomogeneousDetectors
/- A base-point-free family of k+1 positive-degree homogeneous forms on
a complex projective algebraic set yields k+1 linear detecting forms.
The height bound is applied in the coordinate ring of the cone. A missed
nonzero point would supply a smaller prime containing every selected row. -/

namespace W863HomogeneousDetectors

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863Macaulay W863LinearPlanes W863ConeLines
open scoped BigOperators

variable {n k : ℕ}

noncomputable def rows (n : ℕ) : Coordinates n →ₗ[ℂ] Poly n :=
  ∑ i : Fin (n+1), (LinearMap.proj i : Coordinates n →ₗ[ℂ] ℂ).smulRight (MvPolynomial.X i)

theorem rows_apply (v : Coordinates n) : rows n v = linearForm v := by
  simp only [rows, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    MvPolynomial.smul_eq_C_mul, linearForm]

noncomputable def quotientRows (I : Ideal (Poly n)) : Coordinates n →ₗ[ℂ] (Poly n ⧸ I) :=
  (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (rows n)

theorem quotientRows_apply (I : Ideal (Poly n)) (v : Coordinates n) :
    quotientRows I v = Ideal.Quotient.mk I (linearForm v) := by
  change Ideal.Quotient.mk I (rows n v) = _
  rw [rows_apply]

theorem span_rows (I : Ideal (Poly n)) :
    Ideal.span (Set.range (quotientRows I)) = W863ConeVertex.vertex I := by
  classical
  rw [W863ConeVertex.vertex_eq_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v,rfl⟩
    rw [quotientRows_apply, linearForm, map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.subset_span
    refine ⟨Pi.single i 1, ?_⟩
    simp [quotientRows_apply, linearForm, Pi.single_apply, apply_ite]

private theorem vanishing_at {P : Set (Poly n)} {Y : Set (HSpace n)}
    (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (locus : ∀ x, x ∈ Y ↔ ∃ z : Coordinates n, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ P, MvPolynomial.eval z f = 0)
    {z : Coordinates n} (hz : z ≠ 0) (hy : projPt z ∈ Y) :
    ∀ f ∈ P, MvPolynomial.eval z f = 0 := by
  obtain ⟨w, hw, eqn, zero⟩ := (locus _).mp hy
  obtain ⟨a, _, scale⟩ := (projPt_eq_iff hz hw).mp eqn.symm
  have same : z = a • w := funext scale
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  rw [same, W863SegreClosed.eval_smul hd, zero f hf, mul_zero]

/-- The exact homogeneous equations used to present a registered algebraic set. -/
def Presents (P : Set (Poly n)) (Y : Set (HSpace n)) : Prop :=
  (∀ f ∈ P, ∃ d : ℕ, f.IsHomogeneous d) ∧
    ∀ x, x ∈ Y ↔ ∃ z : Coordinates n, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ P, MvPolynomial.eval z f = 0

private theorem origin_of_presentation {P : Set (Poly n)} {Y : Set (HSpace n)}
    (pres : Presents P Y) (nonempty : Y.Nonempty) :
    ∀ f ∈ Ideal.span P, MvPolynomial.eval 0 f = 0 := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨z,_,_,atPoint⟩ := (pres.2 x).mp hx
  intro f hf
  have value : restrictLine z f = 0 := span_on_line P pres.1 z atPoint hf
  simpa only [zero_smul, value, Polynomial.eval_zero] using (eval_line z 0 f).symm

theorem height_of_detectors {P : Set (Poly n)} {Y : Set (HSpace n)}
    (pres : Presents P Y) (nonempty : Y.Nonempty)
    (Q : Fin (k+1) → Poly n) (originQ : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (detect : ∀ z : Coordinates n, z ≠ 0 → projPt z ∈ Y → ∃ i, MvPolynomial.eval z (Q i) ≠ 0) :
    (W863ConeVertex.vertex (Ideal.span P)).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  apply W863ConeVertex.height_le (Ideal.span P) Q (origin_of_presentation pres nonempty) originQ
  intro z pzero qzero
  by_contra nz
  have hy := (pres.2 (projPt z)).mpr ⟨z,nz,rfl,fun f hf => pzero f (Ideal.subset_span hf)⟩
  obtain ⟨i,hi⟩ := detect z nz hy
  exact hi (qzero i)

/-- For every homogeneous presentation of a nonempty algebraic set, the
registered hyperplane bound is exactly the corresponding affine cone
vertex height bound. The statement also applies to nonradical equations. -/
theorem smallSupport_iff_height {P : Set (Poly n)} {Y : Set (HSpace n)}
    (pres : Presents P Y) (nonempty : Y.Nonempty) :
    SmallSupport n k Y ↔ (W863ConeVertex.vertex (Ideal.span P)).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  constructor
  · rintro ⟨_,L,avoids⟩
    apply height_of_detectors pres nonempty (fun i => linearForm (L i))
    · intro i
      exact (eval_linearForm (L i) (0 : Coordinates n)).trans (by simp)
    · intro z nz hy
      obtain ⟨i,hi⟩ := avoids z nz hy
      exact ⟨i, by simpa only [eval_linearForm] using hi⟩
  · intro height
    let I := Ideal.span P
    let m := W863ConeVertex.vertex I
    have origin := origin_of_presentation pres nonempty
    obtain ⟨v, sections⟩ := W863LinearSections.exists_sections (quotientRows I) m
      (W863ConeVertex.vertex_prime I origin) (span_rows I) (k+1) height
    refine ⟨⟨P,pres.1,pres.2⟩,v,?_⟩
    intro z nz hy
    have along : I ≤ RingHom.ker (restrictLine z) :=
      span_on_line P pres.1 z (vanishing_at pres.1 pres.2 nz hy)
    let p := linePrime I z along
    have below : p < m := linePrime_lt I z nz along m (W863ConeVertex.vertex_mk_mem_iff I origin)
    obtain ⟨i, hi⟩ := sections p (linePrime_isPrime I z along) below
    refine ⟨i, fun h => hi ?_⟩
    rw [quotientRows_apply]
    exact row_mem_linePrime I z along (v i) h

/-- The detecting polynomials need only vanish at the origin. -/
theorem smallSupport_of_detectors {Y : Set (HSpace n)} (alg : ProjAlg n Y)
    (Q : Fin (k+1) → Poly n) (originQ : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (detect : ∀ z : Coordinates n, z ≠ 0 → projPt z ∈ Y → ∃ i, MvPolynomial.eval z (Q i) ≠ 0) :
    SmallSupport n k Y := by
  by_cases nonempty : Y.Nonempty
  · obtain ⟨P,hom,locus⟩ := alg
    have pres : Presents P Y := ⟨hom,locus⟩
    exact (smallSupport_iff_height pres nonempty).mpr (height_of_detectors pres nonempty Q originQ detect)
  · exact ⟨alg,0,fun z _ hz => (nonempty ⟨projPt z,hz⟩).elim⟩

theorem smallSupport_of_homogeneous {Y : Set (HSpace n)} (alg : ProjAlg n Y)
    (Q : Fin (k+1) → Poly n) (hQ : ∀ i, ∃ d : ℕ, (Q i).IsHomogeneous (d+1))
    (detect : ∀ z : Coordinates n, z ≠ 0 → projPt z ∈ Y → ∃ i, MvPolynomial.eval z (Q i) ≠ 0) :
    SmallSupport n k Y := by
  apply smallSupport_of_detectors alg Q _ detect
  intro i
  obtain ⟨d, hd⟩ := hQ i
  simpa using W863SegreClosed.eval_smul hd (0 : ℂ) (0 : Coordinates n)

end W863HomogeneousDetectors

-- W863ParameterizedSupport
/- A finite-type coordinate algebra that embeds in an algebra of bounded
transcendence degree has bounded Krull dimension. For a homogeneous cone,
this bounds the height at its vertex and gives the registered linear
hyperplanes detecting its projective locus. -/

namespace W863ParameterizedSupport

open OMA.S_wp_hodge_conjecture
open W863ConeLines W863ConeVertex W863HomogeneousDetectors

/-- Noether normalization produces a polynomial algebra whose prime chains
bound those of `B`. Its independent variables remain independent in `T`. -/
theorem dimension_le_of_embedding {B T : Type*} [CommRing B] [CommRing T]
    [Nontrivial T] [Algebra ℂ B] [Algebra ℂ T] [Algebra.FiniteType ℂ B]
    {q : ℕ} (embed : B →ₐ[ℂ] T) (inj : Function.Injective embed)
    (bound : Algebra.trdeg ℂ T ≤ (q : Cardinal)) :
    ringKrullDim B ≤ (q : WithBot ℕ∞) := by
  let : Nontrivial B := RingHom.domain_nontrivial embed.toRingHom
  obtain ⟨s, g, hg, integral⟩ := exists_integral_inj_algHom_of_fg ℂ B
  have independent : (s : Cardinal) ≤ Algebra.trdeg ℂ T := by
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
      Cardinal.nat_le_lift_iff] using
      lift_trdeg_le_of_injective (embed.comp g) (inj.comp hg)
  have hs : s ≤ q := by exact_mod_cast independent.trans bound
  let : Algebra (MvPolynomial (Fin s) ℂ) B := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) B := ⟨integral⟩
  have contraction : ringKrullDim B ≤ ringKrullDim (MvPolynomial (Fin s) ℂ) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g.toRingHom) (by
      intro I J h
      exact Ideal.IsIntegral.comap_lt_comap (R := MvPolynomial (Fin s) ℂ)
        (show I.asIdeal < J.asIdeal from h))
  calc
    ringKrullDim B ≤ ringKrullDim (MvPolynomial (Fin s) ℂ) := contraction
    _ = (s : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_fin, zero_add]
    _ ≤ (q : WithBot ℕ∞) := by exact_mod_cast hs

/-- The cone on a nonempty projective locus contains the origin, so its
vertex is a prime in the homogeneous coordinate quotient. -/
theorem vertex_height_le_of_embedding {n q : ℕ} {P : Set (Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y) (nonempty : Y.Nonempty)
    {T : Type*} [CommRing T] [Nontrivial T] [Algebra ℂ T]
    (embed : (Poly n ⧸ Ideal.span P) →ₐ[ℂ] T) (inj : Function.Injective embed)
    (bound : Algebra.trdeg ℂ T ≤ (q : Cardinal)) :
    (vertex (Ideal.span P)).height ≤ (q : ℕ∞) := by
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨z, _, _, atPoint⟩ := (pres.2 x).mp hx
  have origin (f : Poly n) (hf : f ∈ Ideal.span P) : MvPolynomial.eval 0 f = 0 := by
    have vanish : restrictLine z f = 0 := span_on_line P pres.1 z atPoint hf
    simpa only [zero_smul, vanish, Polynomial.eval_zero] using (eval_line z 0 f).symm
  let : (vertex (Ideal.span P)).IsPrime := vertex_prime (Ideal.span P) origin
  have height := (Ideal.height_le_ringKrullDim_of_isPrime (I := vertex (Ideal.span P))).trans
    (dimension_le_of_embedding embed inj bound)
  exact WithBot.coe_le_coe.mp (by simpa only [WithBot.coe_natCast] using height)

/-- A cone presentation with at most `j+1` independent parameters gives
`j+1` linear forms with no common projective zero. -/
theorem smallSupport_of_embedding {n j : ℕ} {P : Set (Poly n)} {Y : Set (HSpace n)}
    (pres : Presents P Y) (nonempty : Y.Nonempty)
    {T : Type*} [CommRing T] [Nontrivial T] [Algebra ℂ T]
    (embed : (Poly n ⧸ Ideal.span P) →ₐ[ℂ] T) (inj : Function.Injective embed)
    (bound : Algebra.trdeg ℂ T ≤ ((j+1 : ℕ) : Cardinal)) :
    SmallSupport n j Y :=
  (smallSupport_iff_height pres nonempty).mpr
    (vertex_height_le_of_embedding pres nonempty embed inj bound)

/-- The affine simplex parameters together with one cone scaling parameter
give exactly the bound needed for the polynomial parameter case. -/
theorem smallSupport_of_polynomial_parameters {n j : ℕ} {P : Set (Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y) (nonempty : Y.Nonempty)
    (embed : (Poly n ⧸ Ideal.span P) →ₐ[ℂ] MvPolynomial (Fin (j+1)) ℂ)
    (inj : Function.Injective embed) : SmallSupport n j Y := by
  apply smallSupport_of_embedding pres nonempty embed inj
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast, le_refl]

end W863ParameterizedSupport

-- W863ParametricCone
/- The homogeneous closure of an arbitrary family of projective points.
Restriction to every parameter line identifies its cone coordinate ring
with the algebra generated by the scaled coordinates in a product of
univariate polynomial rings. The parameter functions may have zero divisors. -/
namespace W863ParametricCone

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863Macaulay W863LinearPlanes W863ConeLines W863HomogeneousDetectors
open scoped BigOperators

variable {n j : ℕ} {ι : Type*}

def forms (z : ι → Coordinates n) : Set (Poly n) :=
  {p | (∃ d : ℕ, p.IsHomogeneous d) ∧ ∀ i, MvPolynomial.eval (z i) p = 0}

def locus (z : ι → Coordinates n) : Set (HSpace n) :=
  {A | ∃ v : Coordinates n, v ≠ 0 ∧ projPt v = A ∧ ∀ p ∈ forms z, MvPolynomial.eval v p = 0}

theorem presents (z : ι → Coordinates n) : Presents (forms z) (locus z) :=
  ⟨fun _ hp => hp.1, fun _ => Iff.rfl⟩

theorem mem_locus (z : ι → Coordinates n) (i : ι) (nz : z i ≠ 0) : projPt (z i) ∈ locus z :=
  ⟨z i,nz,rfl,fun _ hp => hp.2 i⟩

/-- Every projective algebraic set containing the family also contains its
homogeneous closure. The inclusion uses the projectors directly. -/
theorem locus_subset (z : ι → Coordinates n) (nz : ∀ i, z i ≠ 0)
    {X : Set (HSpace n)} (alg : ProjAlg n X) (inside : ∀ i, projPt (z i) ∈ X) : locus z ⊆ X := by
  obtain ⟨P,hom,describes⟩ := alg
  have includes : P ⊆ forms z := by
    intro f hf
    refine ⟨hom f hf, fun i => ?_⟩
    obtain ⟨w,hw,eqn,vanish⟩ := (describes _).mp (inside i)
    obtain ⟨a,_,scaled⟩ := (projPt_eq_iff (nz i) hw).mp eqn.symm
    have same : z i = a • w := funext scaled
    obtain ⟨k,hk⟩ := hom f hf
    rw [same, W863SegreClosed.eval_smul hk, vanish f hf, mul_zero]
  rintro A ⟨v,hv,ha,zero⟩
  exact (describes A).mpr ⟨v,hv,ha,fun f hf => zero f (includes hf)⟩

noncomputable def lineFamily (z : ι → Coordinates n) : Poly n →ₐ[ℂ] (ι → Polynomial ℂ) :=
  AlgHom.pi fun i => restrictLine (z i)

/-- The coefficient of the line parameter separates the homogeneous degrees. -/
theorem restriction_homogeneous {v : Coordinates n} {k : ℕ} {f : Poly n}
    (hf : f.IsHomogeneous k) :
    restrictLine v f = Polynomial.C (MvPolynomial.eval v f) * Polynomial.X ^ k := by
  apply Polynomial.funext
  intro t
  rw [eval_line, W863SegreClosed.eval_smul hf, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm]

theorem coefficient_restriction (v : Coordinates n) (f : Poly n) {k : ℕ}
    (hk : k ∈ Finset.range (f.totalDegree+1)) :
    (restrictLine v f).coeff k = MvPolynomial.eval v (MvPolynomial.homogeneousComponent k f) := by
  calc
    (restrictLine v f).coeff k =
        (restrictLine v (∑ i ∈ Finset.range (f.totalDegree+1),
          MvPolynomial.homogeneousComponent i f)).coeff k :=
      congrArg (fun p => (restrictLine v p).coeff k) (MvPolynomial.sum_homogeneousComponent f).symm
    _ = _ := by
      simp only [map_sum, Polynomial.finsetSum_coeff,
        restriction_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, if_pos hk]

/-- The kernel is generated by homogeneous relations even if the family
has multiple branches or its image has several irreducible components. -/
theorem span_eq_kernel (z : ι → Coordinates n) :
    Ideal.span (forms z) = RingHom.ker (lineFamily z) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨⟨k,hk⟩,zero⟩ := hf
    show lineFamily z f = 0
    exact funext fun i => line_zero_of_homogeneous hk (zero i)
  · intro f hf
    have all : ∀ i, restrictLine (z i) f = 0 := fun i =>
      congrFun (show lineFamily z f = 0 from hf) i
    rw [← MvPolynomial.sum_homogeneousComponent f]
    apply Ideal.sum_mem
    intro k hk
    apply Ideal.subset_span
    refine ⟨⟨k, MvPolynomial.homogeneousComponent_isHomogeneous k f⟩, fun i => ?_⟩
    rw [← coefficient_restriction (z i) f hk, all i, Polynomial.coeff_zero]

noncomputable def coordinateEquiv (z : ι → Coordinates n) :
    (Poly n ⧸ Ideal.span (forms z)) ≃ₐ[ℂ] (lineFamily z).range :=
  (Ideal.quotientEquivAlgOfEq ℂ (span_eq_kernel z)).trans (Ideal.quotientKerEquivRange (lineFamily z))

/-- It suffices to bound the actual scaled coordinate algebra. The result
produces the smallest algebraic support and its registered detecting rows. -/
theorem small_locus_of_trdeg [Nonempty ι] (z : ι → Coordinates n) (nz : ∀ i, z i ≠ 0)
    (bound : Algebra.trdeg ℂ (lineFamily z).range ≤ ((j+1 : ℕ) : Cardinal)) :
    SmallSupport n j (locus z) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact W863ParameterizedSupport.smallSupport_of_embedding (presents z)
    ⟨_, mem_locus z i (nz i)⟩ (coordinateEquiv z).toAlgHom (coordinateEquiv z).injective bound

end W863ParametricCone

-- W863RealEquations
/- # Real equations for complex polynomial zero sets

A complex polynomial splits into two real polynomials whenever each input
coordinate does. A family indexed by `ι` then gives real equations indexed
by `ι × Bool`. This also handles a variable and its complex conjugate. -/

namespace W863RealEquations

open MvPolynomial
universe u v w
variable {σ : Type u} {τ : Type v} {ι : Type w}

/-- Split polynomial evaluation into its real and imaginary parts, using
the supplied real polynomials for each variable. -/
theorem components (z : (τ → ℝ) → σ → ℂ) (a b : σ → MvPolynomial τ ℝ)
    (coords : ∀ x i, (z x i).re = eval x (a i) ∧ (z x i).im = eval x (b i))
    (p : MvPolynomial σ ℂ) :
    ∃ r s : MvPolynomial τ ℝ, ∀ x,
      (eval (z x) p).re = eval x r ∧ (eval (z x) p).im = eval x s := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c.re, C c.im, fun _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨r, s, h⟩ := hp
    obtain ⟨t, u, g⟩ := hq
    refine ⟨r + t, s + u, fun x => ?_⟩
    constructor
    · simp only [map_add, Complex.add_re, (h x).1, (g x).1]
    · simp only [map_add, Complex.add_im, (h x).2, (g x).2]
  | mul_X p i hp =>
    obtain ⟨r, s, h⟩ := hp
    refine ⟨r * a i - s * b i, r * b i + s * a i, fun x => ?_⟩
    constructor
    · simp only [map_mul, eval_X, Complex.mul_re, (h x).1, (h x).2,
        (coords x i).1, (coords x i).2, map_sub]
    · simp only [map_mul, eval_X, Complex.mul_im, (h x).1, (h x).2,
        (coords x i).1, (coords x i).2, map_add]

/-- Replace every complex equation by its two real component equations. -/
theorem zeros (z : (τ → ℝ) → σ → ℂ) (a b : σ → MvPolynomial τ ℝ)
    (coords : ∀ x i, (z x i).re = eval x (a i) ∧ (z x i).im = eval x (b i))
    (P : ι → MvPolynomial σ ℂ) :
    ∃ Q : ι × Bool → MvPolynomial τ ℝ, ∀ x,
      (∀ i, eval (z x) (P i) = 0) ↔ ∀ t, eval x (Q t) = 0 := by
  classical
  choose r s h using fun i => components z a b coords (P i)
  let Q : ι × Bool → MvPolynomial τ ℝ := fun t => if t.2 then s t.1 else r t.1
  refine ⟨Q, fun x => ⟨?_, ?_⟩⟩
  · intro vanishes t
    obtain ⟨i, flag⟩ := t
    cases flag
    · change eval x (r i) = 0
      simpa only [vanishes i, Complex.zero_re] using (h i x).1.symm
    · change eval x (s i) = 0
      simpa only [vanishes i, Complex.zero_im] using (h i x).2.symm
  · intro vanishes i
    exact Complex.ext ((h i x).1.trans (vanishes (i, false)))
      ((h i x).2.trans (vanishes (i, true)))

/-- Complex equations restricted to real-valued variables. -/
theorem real_zeros (P : ι → MvPolynomial σ ℂ) :
    ∃ Q : ι × Bool → MvPolynomial σ ℝ, ∀ x : σ → ℝ,
      (∀ i, eval (fun j => (x j : ℂ)) (P i) = 0) ↔ ∀ t, eval x (Q t) = 0 :=
  zeros (fun x i => (x i : ℂ)) X (fun _ => 0) (fun _ _ => by simp) P

/-- The two complex variables attached to each entry are the entry and its
conjugate, in that order. -/
noncomputable def conjugateCoordinates (M : σ → ℂ) : Bool × σ → ℂ
  | (false, i) => M i
  | (true, i) => star (M i)

/-- The corresponding independent real variables are the real and
imaginary parts of each entry. -/
def realCoordinates (M : σ → ℂ) : Bool × σ → ℝ
  | (false, i) => (M i).re
  | (true, i) => (M i).im

private def fromCoordinates (x : Bool × σ → ℝ) (i : σ) : ℂ :=
  ⟨x (false, i), x (true, i)⟩

/-- Equations in entries and conjugate entries cut out the same set as
real polynomial equations in the actual real and imaginary parts. -/
theorem conjugate_zeros (P : ι → MvPolynomial (Bool × σ) ℂ) :
    ∃ Q : ι × Bool → MvPolynomial (Bool × σ) ℝ, ∀ M : σ → ℂ,
      (∀ i, eval (conjugateCoordinates M) (P i) = 0) ↔
        ∀ t, eval (realCoordinates M) (Q t) = 0 := by
  let z := fun x : Bool × σ → ℝ => conjugateCoordinates (fromCoordinates x)
  let a : Bool × σ → MvPolynomial (Bool × σ) ℝ := fun t => X (false, t.2)
  let b : Bool × σ → MvPolynomial (Bool × σ) ℝ :=
    fun t => if t.1 then -X (true, t.2) else X (true, t.2)
  have coords (x : Bool × σ → ℝ) (t : Bool × σ) :
      (z x t).re = eval x (a t) ∧ (z x t).im = eval x (b t) := by
    obtain ⟨flag, i⟩ := t
    cases flag <;> simp [z, a, b, conjugateCoordinates, fromCoordinates]
  obtain ⟨Q, hQ⟩ := zeros z a b coords P
  refine ⟨Q, fun M => ?_⟩
  have eta : fromCoordinates (realCoordinates M) = M :=
    funext fun _ => Complex.ext rfl rfl
  simpa only [z, eta] using hQ (realCoordinates M)

end W863RealEquations

-- W863CoordinateRelations
/- Algebraic relations on small subsets of the coordinate generators bound
transcendence degree even when the coordinate algebra has zero divisors.
An independent family survives in a prime quotient: contract that prime to
zero in the polynomial algebra generated by the family. -/

namespace W863CoordinateRelations

open MvPolynomial

/-- Every algebraically independent family stays independent in some prime
quotient of the ambient algebra. The choice of prime may depend on the family. -/
theorem independent_mod_prime {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (x : ι → A) (hx : AlgebraicIndependent ℂ x) :
    ∃ P : Ideal A, P.IsPrime ∧
      AlgebraicIndependent ℂ ((Ideal.Quotient.mkₐ ℂ P) ∘ x) := by
  let f := (aeval x : MvPolynomial ι ℂ →ₐ[ℂ] A).toRingHom
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp hx
  have contract : ((⊥ : Ideal (MvPolynomial ι ℂ)).map f).comap f = ⊥ := by
    rw [Ideal.map_bot, Ideal.comap_bot_of_injective f hf]
  obtain ⟨P, hP, hzero⟩ :=
    (Ideal.comap_map_eq_self_iff_of_isPrime (f := f) (⊥ : Ideal (MvPolynomial ι ℂ))).mp contract
  refine ⟨P, hP, algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  let π := Ideal.Quotient.mkₐ ℂ P
  have comp : aeval (π ∘ x) = π.comp (aeval x) := by ext; simp [Function.comp_def]
  change aeval (π ∘ x) p = 0 at hp
  rw [comp] at hp
  have hm : p ∈ P.comap f := by
    change f p ∈ P
    exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp hp
  rw [hzero] at hm
  exact Ideal.mem_bot.mp hm

/-- In a domain a transcendence basis can be selected among the generators.
Repeated coordinate values do not affect the bound. -/
theorem domain_trdeg_le {A ι : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Finite ι] (y : ι → A) (gen : Algebra.adjoin ℂ (Set.range y) = ⊤)
    (q : ℕ) (dep : ∀ e : Fin (q+1) ↪ ι, ¬ AlgebraicIndependent ℂ (y ∘ e)) :
    Algebra.trdeg ℂ A ≤ (q : Cardinal) := by
  classical
  let : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range y)) A :=
    ⟨fun a => by
      let z : Algebra.adjoin ℂ (Set.range y) := ⟨a, by rw [gen]; trivial⟩
      exact isAlgebraic_algebraMap (A := A) z⟩
  obtain ⟨B, sub, basis⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range y)
  let : Fintype B := ((Set.finite_range y).subset sub).fintype
  have bound : Fintype.card B ≤ q := by
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (q+1)) (β := B) (by simpa only [Fintype.card_fin] using Nat.succ_le_of_lt h)
    have representatives (b : B) : ∃ i, y i = b.val := sub b.property
    choose idx hi using representatives
    have hinj : Function.Injective idx := by
      intro a b hab
      exact Subtype.ext ((hi a).symm.trans ((congrArg y hab).trans (hi b)))
    let select : Fin (q+1) ↪ ι := e.trans ⟨idx, hinj⟩
    apply dep select
    have eqn : y ∘ select = ((↑) : B → A) ∘ e := funext fun i => hi (e i)
    rw [eqn]
    exact basis.1.comp e e.injective
  rw [← basis.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  exact_mod_cast bound

/-- A nonzero relation on every tuple of q+1 distinct coordinate indices
bounds the transcendence degree of the whole finitely generated algebra. -/
theorem trdeg_le {A ι : Type*} [CommRing A] [Algebra ℂ A] [Finite ι]
    (y : ι → A) (gen : Algebra.adjoin ℂ (Set.range y) = ⊤) (q : ℕ)
    (relations : ∀ e : Fin (q+1) ↪ ι, ∃ p : MvPolynomial (Fin (q+1)) ℂ,
      p ≠ 0 ∧ aeval (y ∘ e) p = 0) : Algebra.trdeg ℂ A ≤ (q : Cardinal) := by
  classical
  rw [Algebra.trdeg]
  refine ciSup_le' ?_
  intro s
  obtain ⟨P, hP, hfamily⟩ := independent_mod_prime ((↑) : s.val → A) s.property
  let := hP
  let π := Ideal.Quotient.mkₐ ℂ P
  have genQ : Algebra.adjoin ℂ (Set.range (π ∘ y)) = ⊤ := by
    rw [Set.range_comp, ← AlgHom.map_adjoin, gen, Algebra.map_top]
    exact (AlgHom.range_eq_top π).mpr (Ideal.Quotient.mkₐ_surjective ℂ P)
  refine hfamily.cardinalMk_le_trdeg.trans (domain_trdeg_le (π ∘ y) genQ q ?_)
  intro e hi
  obtain ⟨p, hp, zero⟩ := relations e
  have original : AlgebraicIndependent ℂ (y ∘ e) := AlgebraicIndependent.of_comp π hi
  exact hp (original.eq_zero_of_aeval_eq_zero p zero)

/-- Krull dimension in the convention used by the projective cone vertex. -/
theorem dimension_le {A ι : Type*} [CommRing A] [Nontrivial A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [Finite ι] (y : ι → A)
    (gen : Algebra.adjoin ℂ (Set.range y) = ⊤) (q : ℕ)
    (relations : ∀ e : Fin (q+1) ↪ ι, ∃ p : MvPolynomial (Fin (q+1)) ℂ,
      p ≠ 0 ∧ aeval (y ∘ e) p = 0) : ringKrullDim A ≤ (q : WithBot ℕ∞) :=
  W863ParameterizedSupport.dimension_le_of_embedding (AlgHom.id ℂ A) Function.injective_id
    (trdeg_le y gen q relations)

end W863CoordinateRelations

-- W863RealConeParameters
/- One real scaling variable suffices for the complex cone. A univariate
complex polynomial is determined by its values on real scalars. The cone
coordinate algebra therefore embeds in the complex algebra generated by
the scaled real and imaginary parts of the original lifts. -/
namespace W863RealConeParameters

open OMA.S_wp_hodge_conjecture W863ParametricCone W863LinearPlanes W863RealEquations

variable {n j : ℕ} {ι : Type*}

noncomputable def realSamples (ι : Type*) : (ι → Polynomial ℂ) →ₐ[ℂ] (ι × ℝ → ℂ) :=
  AlgHom.pi fun u => (Polynomial.aeval (u.2 : ℂ)).comp (Pi.evalAlgHom ℂ (fun _ : ι => Polynomial ℂ) u.1)

theorem realSamples_apply (p : ι → Polynomial ℂ) (u : ι × ℝ) :
    realSamples ι p u = (p u.1).eval (u.2 : ℂ) := by
  rfl

theorem realSamples_injective (ι : Type*) : Function.Injective (realSamples ι) := by
  intro f g same
  funext i
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨x,rfl⟩
  change Polynomial.eval (x : ℂ) (f i) = Polynomial.eval (x : ℂ) (g i)
  simpa only [realSamples_apply] using congrFun same (i,x)

noncomputable def splitCoordinate (z : ι → Coordinates n) (a : Bool × Fin (n+1)) (u : ι × ℝ) : ℂ :=
  ((u.2 * realCoordinates (z u.1) a : ℝ) : ℂ)

noncomputable def splitAlgebra (z : ι → Coordinates n) : Subalgebra ℂ (ι × ℝ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (splitCoordinate z))

theorem scaled_mem (z : ι → Coordinates n) (i : Fin (n+1)) :
    (fun u : ι × ℝ => (u.2 : ℂ) * z u.1 i) ∈ splitAlgebra z := by
  have coord (a : Bool × Fin (n+1)) : splitCoordinate z a ∈ splitAlgebra z :=
    Algebra.subset_adjoin ⟨a,rfl⟩
  have realPart := coord (false,i)
  have imaginaryPart := (splitAlgebra z).mul_mem (coord (true,i)) ((splitAlgebra z).algebraMap_mem Complex.I)
  have equal : (fun u : ι × ℝ => (u.2 : ℂ) * z u.1 i) =
      splitCoordinate z (false,i) + splitCoordinate z (true,i) * algebraMap ℂ (ι × ℝ → ℂ) Complex.I := by
    funext u
    change (u.2 : ℂ) * z u.1 i =
      ((u.2 * (z u.1 i).re : ℝ) : ℂ) + ((u.2 * (z u.1 i).im : ℝ) : ℂ) * Complex.I
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add, Complex.re_add_im]
  rw [equal]
  exact (splitAlgebra z).add_mem realPart imaginaryPart

theorem sample_X (z : ι → Coordinates n) (i : Fin (n+1)) :
    realSamples ι (lineFamily z (MvPolynomial.X i)) =
      fun u : ι × ℝ => (u.2 : ℂ) * z u.1 i := by
  funext u
  rw [realSamples_apply]
  change (W863ConeLines.restrictLine (z u.1) (MvPolynomial.X i)).eval _ = _
  simp only [W863ConeLines.eval_line, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]

theorem samples_mem (z : ι → Coordinates n) (f : W863Macaulay.Poly n) :
    realSamples ι (lineFamily z f) ∈ splitAlgebra z := by
  let F := (realSamples ι).comp (lineFamily z)
  change F f ∈ splitAlgebra z
  induction f using MvPolynomial.induction_on with
  | C c => exact (F.commutes c).symm ▸ (splitAlgebra z).algebraMap_mem c
  | add f g hf hg => simpa only [map_add] using (splitAlgebra z).add_mem hf hg
  | mul_X f i hf =>
      have hi : F (MvPolynomial.X i) ∈ splitAlgebra z := (sample_X z i).symm ▸ scaled_mem z i
      simpa only [map_mul] using (splitAlgebra z).mul_mem hf hi

noncomputable def embedding (z : ι → Coordinates n) :
    (lineFamily z).range →ₐ[ℂ] splitAlgebra z :=
  ((realSamples ι).comp (lineFamily z).range.val).codRestrict (splitAlgebra z) (by
    rintro ⟨_, f, rfl⟩
    exact samples_mem z f)

theorem embedding_injective (z : ι → Coordinates n) : Function.Injective (embedding z) := by
  intro f g same
  apply Subtype.ext
  apply realSamples_injective ι
  exact congrArg Subtype.val same

/-- The geometric support and its inclusion are built from the family.
Only the bound on scaled real coordinate functions is left as input. -/
theorem support [Nonempty ι] (z : ι → Coordinates n) (nz : ∀ i, z i ≠ 0)
    {X : Set (HSpace n)} (hX : ProjAlg n X) (inside : ∀ i, projPt (z i) ∈ X)
    (bound : Algebra.trdeg ℂ (splitAlgebra z) ≤ ((j+1 : ℕ) : Cardinal)) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ ∀ i, projPt (z i) ∈ Y := by
  let i : ι := Classical.choice inferInstance
  let e := (embedding z).comp (coordinateEquiv z).toAlgHom
  have inj : Function.Injective e := (embedding_injective z).comp (coordinateEquiv z).injective
  exact ⟨locus z, locus_subset z nz hX inside,
    W863ParameterizedSupport.smallSupport_of_embedding (presents z) ⟨_,mem_locus z i (nz i)⟩ e inj bound,
    fun k => mem_locus z k (nz k)⟩

/-- The real-scaled coordinate image of a tuple of generators. -/
def tupleImage {m : ℕ} (z : ι → Coordinates n) (a : Fin m → Bool × Fin (n+1)) :
    Set (Fin m → ℝ) :=
  Set.range (fun u : ι × ℝ => fun k => u.2 * realCoordinates (z u.1) (a k))

/-- Real polynomial relations lift to the complex subalgebra generated by
these real-valued functions. Evaluation commutes with the coefficient embedding. -/
theorem trdeg_of_real_relations (z : ι → Coordinates n) (q : ℕ)
    (relations : ∀ a : Fin (q+1) ↪ Bool × Fin (n+1),
      ∃ p : MvPolynomial (Fin (q+1)) ℝ, p ≠ 0 ∧
        ∀ x ∈ tupleImage z a, MvPolynomial.eval x p = 0) :
    Algebra.trdeg ℂ (splitAlgebra z) ≤ (q : Cardinal) := by
  classical
  let y (a : Bool × Fin (n+1)) : splitAlgebra z :=
    ⟨splitCoordinate z a, Algebra.subset_adjoin ⟨a,rfl⟩⟩
  have image : Set.range y =
      ((↑) : splitAlgebra z → (ι × ℝ → ℂ)) ⁻¹' Set.range (splitCoordinate z) := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,eqn⟩
      exact ⟨a, Subtype.ext eqn⟩
  have gen : Algebra.adjoin ℂ (Set.range y) = ⊤ := by
    rw [image]
    exact Algebra.adjoin_adjoin_coe_preimage
  apply W863CoordinateRelations.trdeg_le y gen q
  intro a
  obtain ⟨p,hp,vanish⟩ := relations a
  let f := Complex.ofRealHom
  refine ⟨MvPolynomial.map f p, ?_, ?_⟩
  · exact fun zero => hp (MvPolynomial.map_injective f Complex.ofReal_injective
        (zero.trans (map_zero _).symm))
  · apply Subtype.ext
    funext u
    let ev := (Pi.evalAlgHom ℂ (fun _ : ι × ℝ => ℂ) u).comp (splitAlgebra z).val
    let r (k : Fin (q+1)) : ℝ := u.2 * realCoordinates (z u.1) (a k)
    change ev (MvPolynomial.aeval (y ∘ a) (MvPolynomial.map f p)) = 0
    rw [MvPolynomial.comp_aeval_apply]
    change MvPolynomial.eval (f ∘ r) (MvPolynomial.map f p) = 0
    rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp f r p,
      vanish r ⟨u,rfl⟩, map_zero]

theorem support_of_real_relations [Nonempty ι] (z : ι → Coordinates n) (nz : ∀ i, z i ≠ 0)
    {X : Set (HSpace n)} (hX : ProjAlg n X) (inside : ∀ i, projPt (z i) ∈ X)
    (relations : ∀ a : Fin (j+1+1) ↪ Bool × Fin (n+1),
      ∃ p : MvPolynomial (Fin (j+1+1)) ℝ, p ≠ 0 ∧
        ∀ x ∈ tupleImage z a, MvPolynomial.eval x p = 0) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ ∀ i, projPt (z i) ∈ Y :=
  support z nz hX inside (trdeg_of_real_relations z (j+1) relations)

end W863RealConeParameters

-- W863ThinPolynomial
/- A set with a finite sign presentation and empty interior satisfies a single
nonzero real polynomial equation. The variables may form an arbitrary type. -/
namespace W863ThinPolynomial

open Filter MvPolynomial Set
open scoped Topology

variable {σ ι : Type*}

/-- Near a point where a real polynomial is nonzero its sign is constant. -/
theorem sign_stable (p : MvPolynomial σ ℝ) (x : σ → ℝ) (h : eval x p ≠ 0) :
    ∀ᶠ y in 𝓝 x, SignType.sign (eval y p) = SignType.sign (eval x p) := by
  rcases lt_or_gt_of_ne h with neg | pos
  · have near : ∀ᶠ y in 𝓝 x, eval y p < 0 := p.continuous_eval.continuousAt (Iio_mem_nhds neg)
    exact near.mono fun _ hy => (sign_neg hy).trans (sign_neg neg).symm
  · have near : ∀ᶠ y in 𝓝 x, 0 < eval y p := p.continuous_eval.continuousAt (Ioi_mem_nhds pos)
    exact near.mono fun _ hy => (sign_pos hy).trans (sign_pos pos).symm

theorem relation_of_empty_interior [Fintype ι] (P : ι → MvPolynomial σ ℝ)
    (accept : (ι → SignType) → Prop) (s : Set (σ → ℝ))
    (description : ∀ x, x ∈ s ↔ accept (fun i => SignType.sign (eval x (P i))))
    (thin : interior s = ∅) : ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ s, eval x p = 0 := by
  classical
  let active := Finset.univ.filter fun i => P i ≠ 0
  refine ⟨active.prod P, Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2), ?_⟩
  intro x hx
  have factor : ∃ i ∈ active, eval x (P i) = 0 := by
    by_contra hf
    have stable (i : ι) : ∀ᶠ y in 𝓝 x,
        SignType.sign (eval y (P i)) = SignType.sign (eval x (P i)) := by
      by_cases hp : P i = 0
      · exact Eventually.of_forall fun y => by simp [hp]
      · exact sign_stable _ _ (fun h => hf ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,h⟩)
    have together := Filter.eventually_all.mpr stable
    have inside : x ∈ interior s := mem_interior_iff_mem_nhds.mpr (together.mono fun y eqn =>
      (description y).mpr ((funext eqn).symm ▸ (description x).mp hx))
    rw [thin] at inside
    exact inside
  obtain ⟨i,hi,h⟩ := factor
  rw [map_prod]
  exact Finset.prod_eq_zero hi h

end W863ThinPolynomial

-- W863RCF
/-
Copyright 2026 Lean FRO, LLC and Astrio Labs.
Licensed under the Apache License, Version 2.0. See the accompanying LICENSE and NOTICE.

Adapted from `ChallengeDeps.lean` (benchmark syntax and semantics) and
`Submission.lean` (Forall (Astrio) quantifier elimination), published at
astrio-labs/forall-lean-eval@7650b121f37adc88b413f9fdffb52d951f13dff9.
This version combines the sources in namespace W863RCF, drops the benchmark
harness and square-root example, and adds the existential projection interface.
-/

/-
# Quantifier elimination over the ordered real field

The proof represents sign conditions by polynomial root queries, then eliminates
signed queries through Cauchy-index reciprocity and even-power pseudo-remainders.
The public syntax uses integer constants and de Bruijn variables interpreted in ℝ.
-/

namespace W863RCF

/-- Terms in the language of ordered rings, with de Bruijn variables. -/
inductive Term where
  | var : Nat → Term
  | const : Int → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | neg : Term → Term
  deriving DecidableEq, Repr, Inhabited

/--
Formulas in the language of ordered rings. The connectives are the minimal set
`⊥`, `→`, `∀`; the usual derived connectives are provided as abbreviations below.
-/
inductive Formula where
  | lt : Term → Term → Formula
  | eq : Term → Term → Formula
  /-- Falsity. -/
  | fals : Formula
  | imp : Formula → Formula → Formula
  /-- Universal quantification; binds de Bruijn index `0` in the body. -/
  | all : Formula → Formula
  deriving DecidableEq, Repr, Inhabited

namespace Formula

/-- Negation. -/
def not (φ : Formula) : Formula := .imp φ .fals

/-- Existential quantification; binds de Bruijn index `0` in the body. -/
def ex (φ : Formula) : Formula := φ.not.all.not

end Formula

/-- Extend an environment, binding de Bruijn index `0` to `x`. -/
def cons (x : ℝ) (env : Nat → ℝ) : Nat → ℝ
  | 0 => x
  | i + 1 => env i

/-- Interpretation of a term in `ℝ`. -/
def Term.eval (env : Nat → ℝ) : Term → ℝ
  | .var i => env i
  | .const k => (k : ℝ)
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env

/-- Satisfaction of a formula in `ℝ` under an environment. -/
def Formula.Holds (env : Nat → ℝ) : Formula → Prop
  | .lt a b => a.eval env < b.eval env
  | .eq a b => a.eval env = b.eval env
  | .fals => False
  | .imp φ ψ => φ.Holds env → ψ.Holds env
  | .all φ => ∀ x : ℝ, φ.Holds (cons x env)

/-- A formula is quantifier free if it contains no `Formula.all`. -/
def Formula.IsQF : Formula → Prop
  | .lt _ _ => True
  | .eq _ _ => True
  | .fals => True
  | .imp φ ψ => φ.IsQF ∧ ψ.IsQF
  | .all _ => False

end W863RCF

namespace W863RCF.Helpers

abbrev Env := Nat → ℝ

/-- A predicate on environments represented by the benchmark's quantifier-free syntax. -/
def QFDefinable (P : Env → Prop) : Prop :=
  ∃ φ : Formula, φ.IsQF ∧ ∀ env, φ.Holds env ↔ P env

namespace QFDefinable

theorem of_formula (φ : Formula) (hφ : φ.IsQF) : QFDefinable φ.Holds :=
  ⟨φ, hφ, fun _ => Iff.rfl⟩

theorem congr {P Q : Env → Prop} (hP : QFDefinable P)
    (h : ∀ env, P env ↔ Q env) : QFDefinable Q := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  exact ⟨φ, hφ, fun env => (hφP env).trans (h env)⟩

theorem fals : QFDefinable (fun _ => False) :=
  ⟨.fals, trivial, fun _ => Iff.rfl⟩

theorem imp {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env → Q env) := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  obtain ⟨ψ, hψ, hψQ⟩ := hQ
  exact ⟨.imp φ ψ, ⟨hφ, hψ⟩, fun env => imp_congr (hφP env) (hψQ env)⟩

theorem not {P : Env → Prop} (hP : QFDefinable P) :
    QFDefinable (fun env => ¬ P env) := hP.imp fals

theorem tru : QFDefinable (fun _ => True) := by
  exact fals.not.congr fun _ => not_false_iff

theorem or {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env ∨ Q env) := by
  classical
  exact (hP.not.imp hQ).congr fun _ => by tauto

theorem and {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env ∧ Q env) := by
  classical
  exact (hP.imp hQ.not).not.congr fun _ => by tauto

theorem exists_finset {ι : Type*} (s : Finset ι) (P : ι → Env → Prop)
    (hP : ∀ i ∈ s, QFDefinable (P i)) :
    QFDefinable (fun env => ∃ i ∈ s, P i env) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fals.congr fun _ => by simp
  | @insert i s hi ih =>
    apply ((hP i (Finset.mem_insert_self _ _)).or
      (ih fun j hj => hP j (Finset.mem_insert_of_mem hj))).congr
    intro env
    simp

theorem forall_finset {ι : Type*} (s : Finset ι) (P : ι → Env → Prop)
    (hP : ∀ i ∈ s, QFDefinable (P i)) :
    QFDefinable (fun env => ∀ i ∈ s, P i env) := by
  classical
  exact (exists_finset s (fun i env => ¬ P i env)
    (fun i hi => (hP i hi).not)).not.congr fun _ => by simp

theorem exists_finite {ι : Type*} [Fintype ι] (P : ι → Env → Prop)
    (hP : ∀ i, QFDefinable (P i)) : QFDefinable (fun env => ∃ i, P i env) := by
  exact (exists_finset Finset.univ P (fun i _ => hP i)).congr fun _ => by simp

theorem forall_finite {ι : Type*} [Fintype ι] (P : ι → Env → Prop)
    (hP : ∀ i, QFDefinable (P i)) : QFDefinable (fun env => ∀ i, P i env) := by
  exact (forall_finset Finset.univ P (fun i _ => hP i)).congr fun _ => by simp

end QFDefinable

/-- The one-variable projection property needed for the general construction. -/
def EliminatesOne : Prop :=
  ∀ φ : Formula, φ.IsQF → QFDefinable (fun env => ∃ x : ℝ, φ.Holds (cons x env))

/-- Eliminating a single existential quantifier suffices, including under nested binders. -/
theorem definable_of_eliminatesOne (h : EliminatesOne) (φ : Formula) :
    QFDefinable φ.Holds := by
  induction φ with
  | lt a b => exact QFDefinable.of_formula (.lt a b) trivial
  | eq a b => exact QFDefinable.of_formula (.eq a b) trivial
  | fals => exact QFDefinable.fals
  | imp φ ψ ihφ ihψ => exact ihφ.imp ihψ
  | all φ ih =>
    classical
    obtain ⟨ψ, hψ, hψφ⟩ := ih
    obtain ⟨χ, hχ, hχψ⟩ := h ψ.not ⟨hψ, trivial⟩
    refine ⟨χ.not, ⟨hχ, trivial⟩, ?_⟩
    intro env
    change (¬ χ.Holds env) ↔ ∀ x : ℝ, φ.Holds (cons x env)
    rw [hχψ]
    simp only [Formula.not, Formula.Holds, not_exists]
    exact forall_congr' fun x => not_not.trans (hψφ (cons x env))

/-- A quantifier eliminator constructed from a proof of one-variable projection. -/
noncomputable def qeFrom (h : EliminatesOne) (φ : Formula) : Formula :=
  Classical.choose (definable_of_eliminatesOne h φ)

theorem isQF_qeFrom (h : EliminatesOne) (φ : Formula) : (qeFrom h φ).IsQF :=
  (Classical.choose_spec (definable_of_eliminatesOne h φ)).1

theorem holds_qeFrom (h : EliminatesOne) (φ : Formula) (env : Env) :
    (qeFrom h φ).Holds env ↔ φ.Holds env :=
  (Classical.choose_spec (definable_of_eliminatesOne h φ)).2 env

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial

/-- Integer polynomials in the free parameters. -/
abbrev Coeff := MvPolynomial Nat ℤ

/-- Univariate polynomials whose coefficients are integer polynomials in parameters. -/
abbrev ParamPoly := Polynomial Coeff

noncomputable def coeffEval (env : Env) : Coeff →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) env

noncomputable def specialize (env : Env) (p : ParamPoly) : ℝ[X] :=
  p.map (coeffEval env)

/-- Interpret index zero as the univariate indeterminate, and shift the remaining indices. -/
noncomputable def termPoly : Term → ParamPoly
  | .var 0 => Polynomial.X
  | .var (i + 1) => Polynomial.C (MvPolynomial.X i)
  | .const k => Polynomial.C (MvPolynomial.C k)
  | .add a b => termPoly a + termPoly b
  | .mul a b => termPoly a * termPoly b
  | .neg a => -termPoly a

theorem eval_termPoly (t : Term) (env : Env) (x : ℝ) :
    (specialize env (termPoly t)).eval x = t.eval (cons x env) := by
  induction t with
  | var i => cases i <;> simp [termPoly, specialize, coeffEval, Term.eval, cons]
  | const k => simp [termPoly, specialize, coeffEval, Term.eval]
  | add a b ha hb => simpa [termPoly, specialize, Term.eval] using congrArg₂ (· + ·) ha hb
  | mul a b ha hb => simpa [termPoly, specialize, Term.eval] using congrArg₂ (· * ·) ha hb
  | neg a ha => simpa [termPoly, specialize, Term.eval] using congrArg Neg.neg ha

/-- Every coefficient polynomial can be written using the fixed term constructors. -/
theorem exists_coeffTerm (p : Coeff) :
    ∃ t : Term, ∀ env, t.eval env = coeffEval env p := by
  induction p using MvPolynomial.induction_on with
  | C k => exact ⟨.const k, fun env => by simp [Term.eval, coeffEval]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨.add a b, fun env => by simp [Term.eval, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨.mul a (.var i), fun env => by simp [Term.eval, ha, coeffEval]⟩

theorem qf_coeff_lt (p q : Coeff) :
    QFDefinable (fun env => coeffEval env p < coeffEval env q) := by
  obtain ⟨a, ha⟩ := exists_coeffTerm p
  obtain ⟨b, hb⟩ := exists_coeffTerm q
  exact ⟨.lt a b, trivial, fun env => by simp [Formula.Holds, ha, hb]⟩

theorem qf_coeff_eq (p q : Coeff) :
    QFDefinable (fun env => coeffEval env p = coeffEval env q) := by
  obtain ⟨a, ha⟩ := exists_coeffTerm p
  obtain ⟨b, hb⟩ := exists_coeffTerm q
  exact ⟨.eq a b, trivial, fun env => by simp [Formula.Holds, ha, hb]⟩

theorem qf_coeff_sign (p : Coeff) (s : SignType) :
    QFDefinable (fun env => SignType.sign (coeffEval env p) = s) := by
  cases s with
  | zero => exact (qf_coeff_eq p 0).congr fun env => by simp
  | neg => exact (qf_coeff_lt p 0).congr fun env => by simp [sign_eq_neg_one_iff]
  | pos => exact (qf_coeff_lt 0 p).congr fun env => by simp [sign_eq_one_iff]

noncomputable def atomPolys : Formula → Finset ParamPoly
  | .lt a b => {termPoly a - termPoly b}
  | .eq a b => {termPoly a - termPoly b}
  | .fals => ∅
  | .imp φ ψ => atomPolys φ ∪ atomPolys ψ
  | .all φ => atomPolys φ

/-- Evaluate the Boolean part of a quantifier-free formula from polynomial signs. -/
def signTruth (v : ParamPoly → SignType) : Formula → Prop
  | .lt a b => v (termPoly a - termPoly b) = -1
  | .eq a b => v (termPoly a - termPoly b) = 0
  | .fals => False
  | .imp φ ψ => signTruth v φ → signTruth v ψ
  | .all _ => False

theorem signTruth_congr (φ : Formula) (hφ : φ.IsQF) (v w : ParamPoly → SignType)
    (h : ∀ p ∈ atomPolys φ, v p = w p) : signTruth v φ ↔ signTruth w φ := by
  induction φ with
  | lt a b => simp only [signTruth, h (termPoly a - termPoly b) (by simp [atomPolys])]
  | eq a b => simp only [signTruth, h (termPoly a - termPoly b) (by simp [atomPolys])]
  | fals => rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ hφ.1 (fun p hp => h p (Finset.mem_union_left _ hp)))
      (ihψ hφ.2 (fun p hp => h p (Finset.mem_union_right _ hp)))
  | all φ ih => exact hφ.elim

theorem holds_iff_signTruth (φ : Formula) (hφ : φ.IsQF) (env : Env) (x : ℝ) :
    φ.Holds (cons x env) ↔
      signTruth (fun p => SignType.sign ((specialize env p).eval x)) φ := by
  induction φ with
  | lt a b =>
    simp only [Formula.Holds, signTruth, sign_eq_neg_one_iff]
    simp [specialize, ← eval_termPoly a env x, ← eval_termPoly b env x, sub_neg]
  | eq a b =>
    simp only [Formula.Holds, signTruth, sign_eq_zero_iff]
    simp [specialize, ← eval_termPoly a env x, ← eval_termPoly b env x, sub_eq_zero]
  | fals => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
  | all φ ih => exact hφ.elim

/-- The algebraic projection statement, separated from the formula syntax. -/
def HasSignProjection : Prop :=
  ∀ (s : Finset ParamPoly) (v : s → SignType),
    QFDefinable (fun env => ∃ x : ℝ,
      ∀ p : s, SignType.sign ((specialize env p).eval x) = v p)

theorem QFDefinable.constant (P : Prop) : QFDefinable (fun _ => P) := by
  classical
  by_cases h : P
  · exact QFDefinable.tru.congr fun _ => iff_of_true trivial h
  · exact QFDefinable.fals.congr fun _ => iff_of_false id h

/-- Finite sign projection supplies the missing one-variable elimination step. -/
theorem eliminatesOne_of_signProjection (h : HasSignProjection) : EliminatesOne := by
  classical
  intro φ hφ
  let s := atomPolys φ
  let extend : (s → SignType) → ParamPoly → SignType :=
    fun v p => if hp : p ∈ s then v ⟨p, hp⟩ else 0
  have hd : QFDefinable (fun env => ∃ v : s → SignType,
      signTruth (extend v) φ ∧
        ∃ x : ℝ, ∀ p : s, SignType.sign ((specialize env p).eval x) = v p) :=
    QFDefinable.exists_finite _ fun v =>
      (QFDefinable.constant (signTruth (extend v) φ)).and (h s v)
  apply hd.congr
  intro env
  constructor
  · rintro ⟨v, hv, x, hx⟩
    refine ⟨x, (holds_iff_signTruth φ hφ env x).mpr ?_⟩
    apply (signTruth_congr φ hφ (extend v)
      (fun p => SignType.sign ((specialize env p).eval x)) ?_).mp hv
    intro p hp
    simpa [extend, show p ∈ s from hp] using (hx ⟨p, hp⟩).symm
  · rintro ⟨x, hx⟩
    let v : s → SignType := fun p => SignType.sign ((specialize env p).eval x)
    refine ⟨v, ?_, x, fun _ => rfl⟩
    apply (signTruth_congr φ hφ
      (fun p => SignType.sign ((specialize env p).eval x)) (extend v) ?_).mp
        ((holds_iff_signTruth φ hφ env x).mp hx)
    intro p hp
    simp [extend, v, show p ∈ s from hp]

end W863RCF.Helpers

namespace W863RCF.Helpers

/-- A function with finitely many values, each with a quantifier-free definable fiber. -/
def FiniteQFMap {α : Type*} (f : Env → α) : Prop :=
  ∃ s : Finset α, (∀ env, f env ∈ s) ∧ ∀ a, QFDefinable (fun env => f env = a)

namespace FiniteQFMap

theorem constant {α : Type*} (a : α) : FiniteQFMap (fun _ => a) := by
  classical
  exact ⟨{a}, fun _ => Finset.mem_singleton_self a,
    fun b => QFDefinable.constant (a = b)⟩

theorem pred {α : Type*} {f : Env → α} (hf : FiniteQFMap f) (P : α → Prop) :
    QFDefinable (fun env => P (f env)) := by
  obtain ⟨s, hs, h⟩ := hf
  apply (QFDefinable.exists_finset s (fun a env => f env = a ∧ P a)
    (fun a _ => (h a).and (QFDefinable.constant (P a)))).congr
  intro env
  exact ⟨fun ⟨_, _, he, hp⟩ => he.symm ▸ hp, fun hp => ⟨f env, hs env, rfl, hp⟩⟩

theorem map {α β : Type*} {f : Env → α} (hf : FiniteQFMap f) (g : α → β) :
    FiniteQFMap (fun env => g (f env)) := by
  classical
  have hpred := hf.pred
  obtain ⟨s, hs, _⟩ := hf
  exact ⟨s.image g, fun env => Finset.mem_image_of_mem g (hs env),
    fun b => hpred (fun a => g a = b)⟩

theorem pair {α β : Type*} {f : Env → α} {g : Env → β}
    (hf : FiniteQFMap f) (hg : FiniteQFMap g) :
    FiniteQFMap (fun env => (f env, g env)) := by
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨s ×ˢ t, fun env => Finset.mem_product.mpr ⟨hs env, ht env⟩, ?_⟩
  rintro ⟨a, b⟩
  exact ((h a).and (k b)).congr fun _ => by simp

theorem map₂ {α β γ : Type*} {f : Env → α} {g : Env → β}
    (hf : FiniteQFMap f) (hg : FiniteQFMap g) (k : α → β → γ) :
    FiniteQFMap (fun env => k (f env) (g env)) :=
  (hf.pair hg).map (fun a => k a.1 a.2)

theorem congr {α : Type*} {f g : Env → α} (hf : FiniteQFMap f)
    (h : ∀ env, f env = g env) : FiniteQFMap g := by
  simpa only [show f = g from funext h] using hf

theorem ite {α : Type*} (P : Env → Prop) [DecidablePred P] (hP : QFDefinable P)
    {f g : Env → α} (hf : FiniteQFMap f) (hg : FiniteQFMap g) :
    FiniteQFMap (fun env => if P env then f env else g env) := by
  classical
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro env
    dsimp only
    split_ifs
    · exact Finset.mem_union_left _ (hs env)
    · exact Finset.mem_union_right _ (ht env)
  · intro a
    exact ((hP.and (h a)).or (hP.not.and (k a))).congr
      (fun env => by by_cases he : P env <;> simp [he])

end FiniteQFMap

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial

/-- A signed sum over the distinct real roots of the first polynomial. -/
noncomputable def rootQuery (p q : ParamPoly) (env : Env) : ℚ :=
  ∑ x ∈ (specialize env p).roots.toFinset,
    (SignType.sign ((specialize env q).eval x) : ℚ)

/-- A finite list of sign requirements. -/
abbrev SignConditions := List (ParamPoly × SignType)

def meets (cs : SignConditions) (env : Env) (x : ℝ) : Prop :=
  ∀ c ∈ cs, SignType.sign ((specialize env c.1).eval x) = c.2

/-- A signed sum with additional sign requirements imposed at the roots. -/
noncomputable def constrainedQuery (p : ParamPoly) (cs : SignConditions) (q : ParamPoly)
    (env : Env) : ℚ := by
  classical
  exact ∑ x ∈ (specialize env p).roots.toFinset,
    if meets cs env x then (SignType.sign ((specialize env q).eval x) : ℚ) else 0

def weight₀ (s : SignType) : ℚ := if s = 0 then 1 else 0

def weight₁ (s : SignType) : ℚ := (s : ℚ) / 2

def weight₂ (s : SignType) : ℚ := if s = 0 then -1 else 1 / 2

/-- Interpolation of a sign indicator on the three-point set `{-1, 0, 1}`. -/
theorem sign_indicator (s t : SignType) :
    (if t = s then (1 : ℚ) else 0) =
      weight₀ s + weight₁ s * (t : ℚ) + weight₂ s * (t : ℚ) ^ 2 := by
  cases s <;> cases t <;> norm_num [weight₀, weight₁, weight₂]
  decide

theorem weighted_sign_indicator (s t : SignType) (z : ℚ) :
    (if t = s then z else 0) =
      weight₀ s * z + weight₁ s * (z * (t : ℚ)) + weight₂ s * (z * (t : ℚ) ^ 2) := by
  calc
    _ = (if t = s then (1 : ℚ) else 0) * z := by split_ifs <;> simp
    _ = _ := by rw [sign_indicator]; ring

theorem constrainedQuery_nil (p q : ParamPoly) :
    constrainedQuery p [] q = rootQuery p q := by
  funext env
  simp [constrainedQuery, rootQuery, meets]

/-- A new sign constraint is reduced to three queries with one fewer constraint. -/
theorem constrainedQuery_cons (p a q : ParamPoly) (s : SignType) (cs : SignConditions)
    (env : Env) :
    constrainedQuery p ((a, s) :: cs) q env =
      weight₀ s * constrainedQuery p cs q env +
      weight₁ s * constrainedQuery p cs (q * a) env +
      weight₂ s * constrainedQuery p cs (q * a ^ 2) env := by
  classical
  simp only [constrainedQuery, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hm : meets ((a, s) :: cs) env x ↔
      SignType.sign ((specialize env a).eval x) = s ∧ meets cs env x := by
    simp [meets]
  by_cases hc : meets cs env x
  · simp only [hm, hc, and_true, if_true]
    simp only [specialize, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
      Polynomial.eval_pow, sign_mul, sign_pow, SignType.coe_mul, SignType.coe_pow]
    exact weighted_sign_indicator s _ _
  · simp [hm, hc]

/-- The outstanding algebraic input: each Tarski query has finitely many definable values. -/
def HasRootQueries : Prop :=
  ∀ p q : ParamPoly, FiniteQFMap (rootQuery p q)

theorem finiteQF_constrainedQuery (h : HasRootQueries) (p : ParamPoly)
    (cs : SignConditions) (q : ParamPoly) : FiniteQFMap (constrainedQuery p cs q) := by
  induction cs generalizing q with
  | nil => simpa only [constrainedQuery_nil] using h p q
  | cons c cs ih =>
    obtain ⟨a, s⟩ := c
    have hf := ((ih q).pair ((ih (q * a)).pair (ih (q * a ^ 2)))).map
      (fun v => weight₀ s * v.1 + weight₁ s * v.2.1 + weight₂ s * v.2.2)
    exact hf.congr fun env => (constrainedQuery_cons p a q s cs env).symm

theorem constrainedQuery_one_pos_iff (p : ParamPoly) (cs : SignConditions) (env : Env) :
    0 < constrainedQuery p cs 1 env ↔
      ∃ x ∈ (specialize env p).roots.toFinset, meets cs env x := by
  classical
  simp only [constrainedQuery, specialize, Polynomial.map_one, Polynomial.eval_one,
    sign_one, SignType.coe_one]
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => by split_ifs <;> norm_num)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  split_ifs <;> simp_all

/-- All simultaneous sign requirements at real roots follow from signed root queries. -/
theorem qf_exists_root_meets (h : HasRootQueries) (p : ParamPoly) (cs : SignConditions) :
    QFDefinable (fun env =>
      ∃ x ∈ (specialize env p).roots.toFinset, meets cs env x) :=
  ((finiteQF_constrainedQuery h p cs 1).pred (0 < ·)).congr
    (constrainedQuery_one_pos_iff p cs)

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial

/-- An explicit finite range for a query, independent of the parameter values. -/
noncomputable def queryValues (p : ParamPoly) : Finset ℚ :=
  (Finset.Icc (-(p.natDegree : ℤ)) (p.natDegree : ℤ)).image (fun z : ℤ => (z : ℚ))

theorem rootQuery_mem_queryValues (p q : ParamPoly) (env : Env) :
    rootQuery p q env ∈ queryValues p := by
  classical
  let s := (specialize env p).roots.toFinset
  let v : ℝ → ℤ := fun x => (SignType.sign ((specialize env q).eval x) : ℤ)
  have hcard : s.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  have hlo : ∀ x, -1 ≤ v x := by
    intro x
    dsimp [v]
    cases SignType.sign ((specialize env q).eval x) <;> norm_num
  have hhi : ∀ x, v x ≤ 1 := by
    intro x
    dsimp [v]
    cases SignType.sign ((specialize env q).eval x) <;> norm_num
  have hsumlo : -(p.natDegree : ℤ) ≤ ∑ x ∈ s, v x := by
    have h₁ := Finset.sum_le_sum (s := s) (fun x _ => hlo x)
    have h₂ : (s.card : ℤ) ≤ p.natDegree := by exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at h₁
    omega
  have hsumhi : ∑ x ∈ s, v x ≤ (p.natDegree : ℤ) := by
    have h₁ := Finset.sum_le_sum (s := s) (fun x _ => hhi x)
    have h₂ : (s.card : ℤ) ≤ p.natDegree := by exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h₁
    omega
  refine Finset.mem_image.mpr ⟨∑ x ∈ s, v x, Finset.mem_Icc.mpr ⟨hsumlo, hsumhi⟩, ?_⟩
  simp [rootQuery, s, v]

/-- Only definability of the individual query fibers remains; boundedness is automatic. -/
theorem hasRootQueries_of_definable_fibers
    (h : ∀ (p q : ParamPoly) (r : ℚ),
      QFDefinable (fun env => rootQuery p q env = r)) : HasRootQueries := by
  intro p q
  exact ⟨queryValues p, rootQuery_mem_queryValues p q, h p q⟩

/-- Specialization to the zero polynomial is a finite conjunction of coefficient tests. -/
theorem qf_specialize_zero (p : ParamPoly) :
    QFDefinable (fun env => specialize env p = 0) := by
  apply (QFDefinable.forall_finset p.support
    (fun i env => coeffEval env (p.coeff i) = 0)
    (fun i _ => (qf_coeff_eq (p.coeff i) 0).congr (fun _ => by simp))).congr
  intro env
  constructor
  · intro h
    ext i
    simp only [specialize, Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i ∈ p.support
    · exact h i hi
    · rw [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  · intro hp i _
    have hi := congrArg (fun q : ℝ[X] => q.coeff i) hp
    simpa [specialize] using hi

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial
open Polynomial

/-- The first nonzero Taylor coefficient at a point. It is zero for the zero polynomial. -/
noncomputable def localCoeff (p : ℝ[X]) (a : ℝ) : ℝ :=
  (p.comp (X + C a)).trailingCoeff

theorem localCoeff_eq_coeff (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p.comp (X + C a)).coeff (p.rootMultiplicity a) := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  rfl

theorem localCoeff_eq_div (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p /ₘ (X - C a) ^ p.rootMultiplicity a).eval a :=
  eval_divByMonic_eq_trailingCoeff_comp.symm

@[simp] theorem localCoeff_zero (a : ℝ) : localCoeff 0 a = 0 := by
  simp [localCoeff]

theorem localCoeff_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) : localCoeff p a ≠ 0 := by
  rw [localCoeff_eq_div]
  exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hp

theorem localCoeff_mul (p q : ℝ[X]) (a : ℝ) :
    localCoeff (p * q) a = localCoeff p a * localCoeff q a := by
  simp only [localCoeff, mul_comp, trailingCoeff_mul]

@[simp] theorem localCoeff_C (c a : ℝ) : localCoeff (C c) a = c := by
  simp [localCoeff, trailingCoeff]

noncomputable def localCoeffHom (a : ℝ) : ℝ[X] →*₀ ℝ where
  toFun p := localCoeff p a
  map_zero' := localCoeff_zero a
  map_one' := by simp [localCoeff, trailingCoeff]
  map_mul' p q := localCoeff_mul p q a

theorem localCoeff_pow (p : ℝ[X]) (n : ℕ) (a : ℝ) :
    localCoeff (p ^ n) a = localCoeff p a ^ n := (localCoeffHom a).map_pow p n

theorem localCoeff_prod {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (a : ℝ) :
    localCoeff (∏ i ∈ s, p i) a = ∏ i ∈ s, localCoeff (p i) a :=
  map_prod (localCoeffHom a) p s

theorem localCoeff_of_eval_ne_zero {p : ℝ[X]} {a : ℝ} (ha : p.eval a ≠ 0) :
    localCoeff p a = p.eval a := by
  rw [localCoeff_eq_div, rootMultiplicity_eq_zero ha, pow_zero, divByMonic_one]

theorem localCoeff_derivative {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : p.IsRoot a) :
    localCoeff p.derivative a = (p.rootMultiplicity a : ℝ) * localCoeff p a := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hc : p.derivative.comp (X + C a) = (p.comp (X + C a)).derivative := by
    simp [derivative_comp]
  rw [localCoeff_eq_coeff, derivative_rootMultiplicity_of_root ha, hc, coeff_derivative,
    Nat.sub_add_cancel hm, ← localCoeff_eq_coeff]
  have hcast : ((p.rootMultiplicity a - 1 : ℕ) : ℝ) + 1 = (p.rootMultiplicity a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hm
  rw [hcast]
  ring

/-- A local Cauchy index. A pole contributes its sign when its order is odd. -/
noncomputable def localIndex (p q : ℝ[X]) (a : ℝ) : ℚ :=
  if q.rootMultiplicity a < p.rootMultiplicity a ∧
      Odd (p.rootMultiplicity a + q.rootMultiplicity a) then
    (SignType.sign (localCoeff p a * localCoeff q a) : ℚ)
  else 0

@[simp] theorem localIndex_zero_left (q : ℝ[X]) (a : ℝ) : localIndex 0 q a = 0 := by
  simp [localIndex]

@[simp] theorem localIndex_zero_right (p : ℝ[X]) (a : ℝ) : localIndex p 0 a = 0 := by
  simp [localIndex]

/-- The logarithmic derivative has one signed contribution at every distinct root. -/
theorem localIndex_derivative_mul {p : ℝ[X]} (hp : p ≠ 0) (q : ℝ[X])
    {a : ℝ} (ha : p.IsRoot a) :
    localIndex p (p.derivative * q) a = (SignType.sign (q.eval a) : ℚ) := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hlc : localCoeff p a ≠ 0 := localCoeff_ne_zero hp a
  have hd : p.derivative ≠ 0 := by
    intro hz
    have hh := localCoeff_derivative hp ha
    rw [hz, localCoeff_zero] at hh
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hlc hh.symm
  by_cases hq : q = 0
  · simp [hq]
  have hmprod : (p.derivative * q).rootMultiplicity a =
      p.rootMultiplicity a - 1 + q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero hd hq), derivative_rootMultiplicity_of_root ha]
  by_cases hqa : q.eval a = 0
  · have hmq : 0 < q.rootMultiplicity a := (rootMultiplicity_pos hq).mpr hqa
    simp [localIndex, hmprod, show ¬ (p.rootMultiplicity a - 1 + q.rootMultiplicity a <
      p.rootMultiplicity a) by omega, hqa]
  · have hmq : q.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hqa
    have hlt : p.rootMultiplicity a - 1 < p.rootMultiplicity a := by omega
    have hodd : Odd (p.rootMultiplicity a + (p.rootMultiplicity a - 1)) := by
      refine ⟨p.rootMultiplicity a - 1, ?_⟩
      omega
    rw [localIndex, hmprod, hmq, add_zero, if_pos ⟨hlt, hodd⟩,
      localCoeff_mul, localCoeff_derivative hp ha, localCoeff_of_eval_ne_zero hqa]
    have hpos : 0 < (p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2 :=
      mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_ne_zero hlc)
    rw [show localCoeff p a * ((p.rootMultiplicity a : ℝ) * localCoeff p a * q.eval a) =
        ((p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2) * q.eval a by ring,
      sign_mul, sign_pos hpos, one_mul]

/-- Sum of local pole contributions over the real roots of the denominator. -/
noncomputable def cauchyIndex (p q : ℝ[X]) : ℚ :=
  ∑ a ∈ p.roots.toFinset, localIndex p q a

theorem localData_add_of_order_lt {p q : ℝ[X]} (hp : p ≠ 0) (a : ℝ)
    (h : p.rootMultiplicity a < q.rootMultiplicity a) :
    (p + q).rootMultiplicity a = p.rootMultiplicity a ∧
      localCoeff (p + q) a = localCoeff p a := by
  have hqcoeff : (q.comp (X + C a)).coeff (p.rootMultiplicity a) = 0 := by
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rwa [← rootMultiplicity_eq_natTrailingDegree]
  have hcoeff : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) = localCoeff p a := by
    simp only [add_comp, coeff_add, hqcoeff, add_zero, ← localCoeff_eq_coeff]
  have hn : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) ≠ 0 := by
    rw [hcoeff]
    exact localCoeff_ne_zero hp a
  have hpq : p + q ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hupper : (p + q).rootMultiplicity a ≤ p.rootMultiplicity a := by
    rw [rootMultiplicity_eq_natTrailingDegree]
    exact natTrailingDegree_le_of_ne_zero hn
  have hlower : p.rootMultiplicity a ≤ (p + q).rootMultiplicity a := by
    simpa only [min_eq_left h.le] using rootMultiplicity_add a hpq
  have hm := le_antisymm hupper hlower
  exact ⟨hm, by rw [localCoeff_eq_coeff, hm, hcoeff]⟩

theorem localIndex_mul_right (p r : ℝ[X]) (a : ℝ) : localIndex p (p * r) a = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  simp [localIndex, hm, show ¬ (p.rootMultiplicity a + r.rootMultiplicity a <
    p.rootMultiplicity a) by omega]

/-- Adding a polynomial to a rational function does not change its local pole contribution. -/
theorem localIndex_add_mul (p q r : ℝ[X]) (a : ℝ) :
    localIndex p (q + p * r) a = localIndex p q a := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hq : q = 0
  · simp [hq, localIndex_mul_right]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  by_cases hlt : q.rootMultiplicity a < p.rootMultiplicity a
  · have hlt' : q.rootMultiplicity a < (p * r).rootMultiplicity a := by
      rw [hm]
      omega
    obtain ⟨ho, hc⟩ := localData_add_of_order_lt hq a hlt'
    simp only [localIndex, ho, hc]
  · have hge : p.rootMultiplicity a ≤ q.rootMultiplicity a := Nat.le_of_not_gt hlt
    by_cases hsum : q + p * r = 0
    · simp [hsum, localIndex, show ¬ (q.rootMultiplicity a < p.rootMultiplicity a) from hlt]
    · have hnew : p.rootMultiplicity a ≤ (q + p * r).rootMultiplicity a := by
        apply le_trans (le_min hge ?_) (rootMultiplicity_add a hsum)
        rw [hm]
        omega
      simp [localIndex, hlt, not_lt.mpr hnew]

/-- Euclidean remainders preserve the Cauchy index with a fixed denominator. -/
theorem cauchyIndex_mod (p q : ℝ[X]) : cauchyIndex p (q % p) = cauchyIndex p q := by
  classical
  apply Finset.sum_congr rfl
  intro a _
  have h := localIndex_add_mul p (q % p) (q / p) a
  simpa only [EuclideanDomain.mod_add_div] using h.symm

theorem localIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    localIndex p (C c * q) a = localIndex p q a := by
  by_cases hq : q = 0
  · simp [hq]
  have hm : (C c * q).rootMultiplicity a = q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc.ne') hq), rootMultiplicity_C,
      zero_add]
  simp only [localIndex, hm]
  split_ifs
  · rw [localCoeff_mul, localCoeff_C,
      mul_left_comm (localCoeff p a) c (localCoeff q a), sign_mul, sign_pos hc, one_mul]
  · rfl

theorem cauchyIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    cauchyIndex p (C c * q) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_C_mul_pos p q hc a)

theorem cauchyIndex_add_mul (p q r : ℝ[X]) :
    cauchyIndex p (q + p * r) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_add_mul p q r a)

theorem cauchyIndex_of_natDegree_zero {p : ℝ[X]} (hp : p.natDegree = 0) (q : ℝ[X]) :
    cauchyIndex p q = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp]
  simp [cauchyIndex]

/-- Half the change of sign of a polynomial across a real root. -/
noncomputable def polyJump (p : ℝ[X]) (a : ℝ) : ℚ :=
  if Odd (p.rootMultiplicity a) then (SignType.sign (localCoeff p a) : ℚ) else 0

theorem localIndex_reciprocal (p q : ℝ[X]) (a : ℝ) :
    localIndex p q a + localIndex q p a = polyJump (p * q) a := by
  by_cases hp : p = 0
  · simp [hp, polyJump]
  by_cases hq : q = 0
  · simp [hq, polyJump]
  rw [polyJump, rootMultiplicity_mul (mul_ne_zero hp hq), localCoeff_mul]
  rcases lt_trichotomy (p.rootMultiplicity a) (q.rootMultiplicity a) with hlt | heq | hgt
  · simp [localIndex, hlt, hlt.not_gt, Nat.add_comm, mul_comm]
  · have he : ¬ Odd (q.rootMultiplicity a + q.rootMultiplicity a) :=
      Nat.not_odd_iff_even.mpr ⟨_, rfl⟩
    simp [localIndex, heq, he]
  · simp [localIndex, hgt, hgt.not_gt]

noncomputable def polyJumpSum (p : ℝ[X]) : ℚ := ∑ a ∈ p.roots.toFinset, polyJump p a

/-- Reciprocity reduces the two Cauchy indices to the total sign change of a polynomial. -/
theorem cauchyIndex_reciprocal (p q : ℝ[X]) :
    cauchyIndex p q + cauchyIndex q p = polyJumpSum (p * q) := by
  classical
  by_cases hp : p = 0
  · simp [hp, cauchyIndex, polyJumpSum]
  by_cases hq : q = 0
  · simp [hq, cauchyIndex, polyJumpSum]
  have hpq := mul_ne_zero hp hq
  have hs₁ : p.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_left
  have hs₂ : q.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_right
  have hsum₁ : cauchyIndex p q = ∑ a ∈ (p * q).roots.toFinset, localIndex p q a := by
    apply Finset.sum_subset hs₁
    intro a _ ha
    have hn : ¬ p.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  have hsum₂ : cauchyIndex q p = ∑ a ∈ (p * q).roots.toFinset, localIndex q p a := by
    apply Finset.sum_subset hs₂
    intro a _ ha
    have hn : ¬ q.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  rw [hsum₁, hsum₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => localIndex_reciprocal p q a)

/-- The Tarski query is the Cauchy index of `p' * q / p`. -/
theorem rootQuery_eq_cauchyIndex (p q : ParamPoly) (env : Env) :
    rootQuery p q env = cauchyIndex (specialize env p)
      ((specialize env p).derivative * specialize env q) := by
  classical
  by_cases hp : specialize env p = 0
  · simp [rootQuery, cauchyIndex, hp]
  apply Finset.sum_congr rfl
  intro a ha
  exact (localIndex_derivative_mul hp (specialize env q)
    ((mem_roots hp).mp (Multiset.mem_toFinset.mp ha))).symm

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial
open Polynomial

noncomputable def orderSign (a b : ℝ) : ℚ := if a < b then -1 else 1

noncomputable def orderSignSum (s : Finset ℝ) : ℚ :=
  ∑ a ∈ s, ∏ b ∈ s, orderSign a b

/-- Alternating signs of a finite ordered set telescope to its parity. -/
theorem orderSignSum_eq (s : Finset ℝ) :
    orderSignSum s = if Odd s.card then 1 else 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [orderSignSum]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt a h).false
    have htop : (∏ b ∈ s, orderSign a b) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      exact if_neg (hlt b hb).not_gt
    have hrest : (∑ b ∈ s, orderSign b a * ∏ c ∈ s, orderSign b c) =
        -orderSignSum s := by
      rw [orderSignSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [orderSign, if_pos (hlt b hb), neg_one_mul]
    have hrec : orderSignSum (insert a s) = 1 - orderSignSum s := by
      simp only [orderSignSum, Finset.sum_insert ha, Finset.prod_insert ha]
      rw [show orderSign a a = 1 by simp [orderSign], one_mul, htop, hrest]
      simp only [sub_eq_add_neg, orderSignSum]
    rw [hrec, ih, Finset.card_insert_of_notMem ha]
    have hpar : Odd (s.card + 1) ↔ ¬ Odd s.card := by
      simp only [Nat.odd_iff]
      omega
    simp only [hpar]
    by_cases h : Odd s.card <;> simp [h]

theorem sign_eval_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) (x : ℝ) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  have hn : ∀ y, ¬ p.IsRoot y := by
    intro y hy
    have hm := (mem_roots hp).mpr hy
    simp only [hr, Multiset.notMem_zero] at hm
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have he : p.eval x < 0 := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (fun y hy => (hn y hy).elim) hneg.le
    rw [sign_neg he, sign_neg hneg]
  · have he : 0 < p.eval x := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy => (hn y hy).elim) hpos.le
    rw [sign_pos he, sign_pos hpos]

theorem even_natDegree_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) :
    Even p.natDegree := by
  have hn : ∀ y, ¬ p.IsRoot y := by
    intro y hy
    have hm := (mem_roots hp).mpr hy
    simp only [hr, Multiset.notMem_zero] at hm
  by_contra he
  have ho : Odd p.natDegree := Nat.not_even_iff_odd.mp he
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have h₁ : p.eval 0 < 0 := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (fun y hy => (hn y hy).elim) hneg.le
    have h₂ : Int.negOnePow p.natDegree * p.eval 0 < 0 :=
      negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos
        (fun y hy => (hn y hy).elim) hneg.le
    rw [Int.negOnePow_odd _ (by exact_mod_cast ho)] at h₂
    norm_num at h₂
    linarith
  · have h₁ : 0 < p.eval 0 := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy => (hn y hy).elim) hpos.le
    have h₂ : 0 < Int.negOnePow p.natDegree * p.eval 0 :=
      zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
        (fun y hy => (hn y hy).elim) hpos.le
    rw [Int.negOnePow_odd _ (by exact_mod_cast ho)] at h₂
    norm_num at h₂
    linarith

noncomputable def activeRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun a => Odd (p.rootMultiplicity a))

theorem sign_localCoeff_linear (a b : ℝ) :
    SignType.sign (localCoeff (X - C b) a) = if a < b then -1 else 1 := by
  by_cases he : a = b
  · subst b
    simp [localCoeff, sub_comp, trailingCoeff, natTrailingDegree_X]
  have hn : (X - C b : ℝ[X]).eval a ≠ 0 := by simpa using sub_ne_zero.mpr he
  rw [localCoeff_of_eval_ne_zero hn]
  simp only [eval_sub, eval_X, eval_C]
  rcases lt_or_gt_of_ne he with hlt | hgt
  · rw [if_pos hlt, sign_neg (sub_neg.mpr hlt)]
  · rw [if_neg hgt.not_gt, sign_pos (sub_pos.mpr hgt)]

theorem sign_localCoeff_roots {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    SignType.sign (localCoeff p a) = SignType.sign p.leadingCoeff *
      ∏ b ∈ activeRoots p, (if a < b then (-1 : SignType) else 1) := by
  classical
  obtain ⟨r, hfac, _, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hrlead : r.leadingCoeff = p.leadingCoeff := by
    have hh := congrArg leadingCoeff hfac
    simpa only [leadingCoeff_mul, (monic_multisetProd_X_sub_C p.roots).leadingCoeff, one_mul]
      using hh
  have hran : r.eval a ≠ 0 := by
    intro hz
    have hm := (mem_roots hrne).mpr hz
    simp only [hr, Multiset.notMem_zero] at hm
  have hrlocal : SignType.sign (localCoeff r a) = SignType.sign p.leadingCoeff := by
    rw [localCoeff_of_eval_ne_zero hran, sign_eval_of_roots_empty hrne hr, hrlead]
  rw [prod_multiset_root_eq_finset_root] at hfac
  conv_lhs => rw [← hfac, localCoeff_mul, sign_mul, hrlocal]
  rw [mul_comm]
  congr 1
  rw [localCoeff_prod]
  change signHom (∏ b ∈ p.roots.toFinset, localCoeff ((X - C b) ^ p.rootMultiplicity b) a) = _
  rw [map_prod]
  simp only [signHom_apply, localCoeff_pow, sign_pow]
  rw [activeRoots, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro b _
  by_cases ho : Odd (p.rootMultiplicity b)
  · rw [if_pos ho, SignType.pow_odd _ ho, sign_localCoeff_linear]
  · rw [if_neg ho, SignType.pow_even _ (Nat.not_odd_iff_even.mp ho)
      (sign_ne_zero.mpr (localCoeff_ne_zero (X_sub_C_ne_zero b) a))]

theorem odd_activeRoots_iff {p : ℝ[X]} (hp : p ≠ 0) :
    Odd (activeRoots p).card ↔ Odd p.natDegree := by
  classical
  obtain ⟨r, hfac, hdeg, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hre := even_natDegree_of_roots_empty hrne hr
  have hc : (∑ a ∈ p.roots.toFinset, p.rootMultiplicity a) = p.roots.card := by
    simpa only [← count_roots] using Multiset.toFinset_sum_count_eq p.roots
  have hs : Odd p.roots.card ↔ Odd (activeRoots p).card := by
    rw [← hc]
    exact Finset.odd_sum_iff_odd_card_odd _
  apply hs.symm.trans
  rw [← hdeg, Nat.odd_add]
  simp [hre]

/-- Total sign change of a polynomial, expressed only using its degree and leading coefficient. -/
theorem polyJumpSum_eq (p : ℝ[X]) :
    polyJumpSum p = if Odd p.natDegree then (SignType.sign p.leadingCoeff : ℚ) else 0 := by
  classical
  by_cases hp : p = 0
  · simp [hp, polyJumpSum]
  have hlocal (a : ℝ) : (SignType.sign (localCoeff p a) : ℚ) =
      (SignType.sign p.leadingCoeff : ℚ) * ∏ b ∈ activeRoots p, orderSign a b := by
    rw [sign_localCoeff_roots hp a, SignType.coe_mul]
    congr 1
    change SignType.castHom (∏ b ∈ activeRoots p, if a < b then (-1 : SignType) else 1) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b _
    by_cases hab : a < b <;> simp [orderSign, hab]
  simp only [polyJumpSum, polyJump, hlocal]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  change (SignType.sign p.leadingCoeff : ℚ) * orderSignSum (activeRoots p) = _
  rw [orderSignSum_eq]
  simp only [odd_activeRoots_iff hp]
  split_ifs <;> simp

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial
open Polynomial

theorem qf_specialize_natDegree_le (p : ParamPoly) (n : ℕ) :
    QFDefinable (fun env => (specialize env p).natDegree ≤ n) := by
  apply (QFDefinable.forall_finset (p.support.filter (n < ·))
    (fun i env => coeffEval env (p.coeff i) = 0)
    (fun i _ => (qf_coeff_eq (p.coeff i) 0).congr (fun _ => by simp))).congr
  intro env
  rw [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i hi
    simp only [specialize, coeff_map]
    by_cases his : i ∈ p.support
    · exact h i (Finset.mem_filter.mpr ⟨his, hi⟩)
    · rw [mem_support_iff, not_not] at his
      simp [his]
  · intro h i hi
    simpa [specialize] using h i (Finset.mem_filter.mp hi).2

theorem qf_specialize_natDegree_eq (p : ParamPoly) (n : ℕ) :
    QFDefinable (fun env => (specialize env p).natDegree = n) := by
  cases n with
  | zero => exact (qf_specialize_natDegree_le p 0).congr (fun _ => by omega)
  | succ n =>
    exact ((qf_specialize_natDegree_le p (n + 1)).and
      (qf_specialize_natDegree_le p n).not).congr (fun _ => by omega)

theorem finiteQF_coeffSign (p : Coeff) :
    FiniteQFMap (fun env => SignType.sign (coeffEval env p)) := by
  exact ⟨Finset.univ, fun _ => Finset.mem_univ _, qf_coeff_sign p⟩

noncomputable def jumpValue (p : ParamPoly) (env : Env) : ℚ :=
  if Odd (specialize env p).natDegree then (SignType.sign (specialize env p).leadingCoeff : ℚ)
  else 0

theorem qf_jumpValue (p : ParamPoly) (r : ℚ) :
    QFDefinable (fun env => jumpValue p env = r) := by
  have hval (n : ℕ) : QFDefinable (fun env =>
      (if Odd n then (SignType.sign (coeffEval env (p.coeff n)) : ℚ) else 0) = r) := by
    by_cases hn : Odd n
    · exact ((finiteQF_coeffSign (p.coeff n)).pred (fun s => (s : ℚ) = r)).congr
        (fun _ => by simp [hn])
    · exact (QFDefinable.constant ((0 : ℚ) = r)).congr (fun _ => by simp [hn])
  apply (QFDefinable.exists_finset (Finset.range (p.natDegree + 1))
    (fun n env => (specialize env p).natDegree = n ∧
      (if Odd n then (SignType.sign (coeffEval env (p.coeff n)) : ℚ) else 0) = r)
    (fun n _ => (qf_specialize_natDegree_eq p n).and (hval n))).congr
  intro env
  have hlc : (specialize env p).leadingCoeff =
      coeffEval env (p.coeff (specialize env p).natDegree) := by
    simp only [leadingCoeff, specialize, coeff_map]
  constructor
  · rintro ⟨n, _, hn, hv⟩
    subst n
    simpa only [jumpValue, hlc] using hv
  · intro hv
    refine ⟨(specialize env p).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), rfl, ?_⟩
    simpa only [jumpValue, hlc] using hv

theorem finiteQF_jumpValue (p : ParamPoly) : FiniteQFMap (jumpValue p) := by
  classical
  refine ⟨Finset.univ.image (fun s : SignType => (s : ℚ)), ?_, qf_jumpValue p⟩
  intro env
  unfold jumpValue
  split_ifs
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

theorem finiteQF_polyJumpSum (p : ParamPoly) :
    FiniteQFMap (fun env => polyJumpSum (specialize env p)) :=
  (finiteQF_jumpValue p).congr (fun env => (polyJumpSum_eq (specialize env p)).symm)

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial
open Polynomial

/-- Pseudo-division with an even power of the leading coefficient. After specialization
at a nonzero leading coefficient, the multiplier is strictly positive. -/
theorem exists_even_pseudo_remainder (p q : ParamPoly) (hpd : 0 < p.natDegree) :
    ∃ (k : ℕ) (s r : ParamPoly),
      C (p.leadingCoeff ^ (2 * k)) * q = p * s + r ∧ r.natDegree < p.natDegree := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpd
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  induction q using Polynomial.degree_lt_wf.induction with
  | h q ih =>
    by_cases hq : q = 0
    · exact ⟨0, 0, 0, by simp [hq], by simpa using hpd⟩
    by_cases hlow : q.natDegree < p.natDegree
    · exact ⟨0, 0, q, by simp, hlow⟩
    have hqc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    let a : ParamPoly := C q.leadingCoeff * X ^ (q.natDegree - p.natDegree)
    let u : ParamPoly := C p.leadingCoeff * q
    let v : ParamPoly := a * p
    let t : ParamPoly := u - v
    have ha : a ≠ 0 := mul_ne_zero (C_ne_zero.mpr hqc) (pow_ne_zero _ X_ne_zero)
    have hu : u ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hq
    have hv : v ≠ 0 := mul_ne_zero ha hp
    have hnu : u.natDegree = q.natDegree := by
      dsimp [u]
      rw [natDegree_mul (C_ne_zero.mpr hc) hq, natDegree_C, zero_add]
    have hnv : v.natDegree = q.natDegree := by
      dsimp [v]
      rw [natDegree_mul ha hp]
      dsimp [a]
      rw [natDegree_C_mul_X_pow _ _ hqc]
      omega
    have hdu : u.degree = q.degree := by
      rw [degree_eq_natDegree hu, degree_eq_natDegree hq, hnu]
    have hdv : v.degree = q.degree := by
      rw [degree_eq_natDegree hv, degree_eq_natDegree hq, hnv]
    have hlc : u.leadingCoeff = v.leadingCoeff := by
      change (C p.leadingCoeff * q).leadingCoeff =
        ((C q.leadingCoeff * X ^ (q.natDegree - p.natDegree)) * p).leadingCoeff
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C_mul_X_pow]
      exact mul_comm _ _
    have ht : t.degree < q.degree :=
      (degree_sub_lt_left (hdu.trans hdv.symm) hu hlc).trans_eq hdu
    obtain ⟨k, s, r, hid, hr⟩ := ih t ht
    refine ⟨k + 1, C (p.leadingCoeff ^ (2 * k + 1)) * a + C p.leadingCoeff * s,
      C p.leadingCoeff * r, ?_, ?_⟩
    · dsimp [t, u, v] at hid
      simp only [Nat.mul_add, Nat.mul_one, map_pow, map_mul, pow_add, pow_one, pow_two] at hid ⊢
      linear_combination C p.leadingCoeff * hid
    · have hle : (C p.leadingCoeff * r).natDegree ≤ (C p.leadingCoeff).natDegree + r.natDegree :=
        natDegree_mul_le
      simp only [natDegree_C, zero_add] at hle
      exact hle.trans_lt hr

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial
open Polynomial

/-- A symbolic signed-remainder argument: every Cauchy index has definable fibers. -/
theorem finiteQF_cauchyIndex (p q : ParamPoly) :
    FiniteQFMap (fun env => cauchyIndex (specialize env p) (specialize env q)) := by
  classical
  by_cases hd : p.natDegree = 0
  · apply (FiniteQFMap.constant (0 : ℚ)).congr
    intro env
    have hreal : (specialize env p).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact natDegree_map_le.trans hd.le
    exact (cauchyIndex_of_natDegree_zero hreal (specialize env q)).symm
  have hpd : 0 < p.natDegree := Nat.pos_of_ne_zero hd
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpd
  have hedeg : p.eraseLead.natDegree < p.natDegree := by
    by_cases he : p.eraseLead = 0
    · simpa [he] using hpd
    · exact (natDegree_lt_natDegree_iff he).mpr (p.degree_eraseLead_lt hp)
  obtain ⟨k, s, r, hdiv, hrdeg⟩ := exists_even_pseudo_remainder p q hpd
  have hz := finiteQF_cauchyIndex p.eraseLead q
  have hn := (finiteQF_polyJumpSum (p * r)).map₂ (finiteQF_cauchyIndex r p) (· - ·)
  have htest : QFDefinable (fun env => coeffEval env p.leadingCoeff = 0) :=
    (qf_coeff_eq p.leadingCoeff 0).congr (fun _ => by simp)
  apply (FiniteQFMap.ite (fun env => coeffEval env p.leadingCoeff = 0) htest hz hn).congr
  intro env
  split_ifs with hc
  · have he : specialize env p.eraseLead = specialize env p := by
      have hh := congrArg (specialize env) p.eraseLead_add_C_mul_X_pow
      simpa only [specialize, Polynomial.map_add, Polynomial.map_mul, map_C, hc,
        C_0, zero_mul, add_zero] using hh
    rw [he]
  · have hpos : 0 < coeffEval env p.leadingCoeff ^ (2 * k) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero hc) k
    have hdiv' : C (coeffEval env p.leadingCoeff ^ (2 * k)) * specialize env q =
        specialize env p * specialize env s + specialize env r := by
      have hh := congrArg (specialize env) hdiv
      simpa [specialize] using hh
    have hrem : cauchyIndex (specialize env p) (specialize env q) =
        cauchyIndex (specialize env p) (specialize env r) := by
      calc
        _ = cauchyIndex (specialize env p)
            (C (coeffEval env p.leadingCoeff ^ (2 * k)) * specialize env q) :=
          (cauchyIndex_C_mul_pos _ _ hpos).symm
        _ = cauchyIndex (specialize env p)
            (specialize env p * specialize env s + specialize env r) := by rw [hdiv']
        _ = cauchyIndex (specialize env p) (specialize env r) := by
          rw [add_comm, cauchyIndex_add_mul]
    have hrec := cauchyIndex_reciprocal (specialize env p) (specialize env r)
    have hmul : specialize env (p * r) = specialize env p * specialize env r := by
      simp [specialize]
    rw [hmul]
    linarith
termination_by p.natDegree
decreasing_by all_goals assumption

/-- Signed root queries are finite functions whose fibers have quantifier-free formulas. -/
theorem hasRootQueries : HasRootQueries := by
  intro p q
  apply (finiteQF_cauchyIndex p (p.derivative * q)).congr
  intro env
  rw [rootQuery_eq_cauchyIndex]
  congr 1
  simp [specialize, derivative_map]

end W863RCF.Helpers

namespace W863RCF.Helpers

open Filter Set
open scoped Topology Polynomial

/-- A positive objective vanishing on the walls of a sign region has a stationary sample
inside that region, provided the objective tends to zero at infinity. -/
theorem exists_same_sign_isLocalMax {ι : Type*} [Fintype ι]
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (f : ℝ → ℝ) (hf : Continuous f) (hlim : Tendsto f (cocompact ℝ) (𝓝 0))
    (hzero : ∀ y, (∃ i, g i y = 0) → f y = 0)
    (x : ℝ) (hx : ∀ i, g i x ≠ 0) (hfx : 0 < f x) :
    ∃ y, (∀ i, SignType.sign (g i y) = SignType.sign (g i x)) ∧ IsLocalMax f y := by
  let S : Set ℝ := {y | ∀ i, 0 < g i x * g i y}
  let T : Set ℝ := {y | ∀ i, 0 ≤ g i x * g i y}
  have hopen : IsOpen S := by
    simp only [S, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((hg i).const_mul _)
  have hclosed : IsClosed T := by
    simp only [T, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((hg i).const_mul _)
  have hxT : x ∈ T := fun i => mul_self_nonneg _
  have hevent : ∀ᶠ y in cocompact ℝ ⊓ 𝓟 T, f y ≤ f x :=
    ((hlim.eventually (gt_mem_nhds hfx)).mono (fun _ hy => hy.le)).filter_mono inf_le_left
  obtain ⟨y, hyT, hmax⟩ := hf.continuousOn.exists_isMaxOn' hclosed hxT hevent
  have hfy : 0 < f y := hfx.trans_le (hmax hxT)
  have hyS : y ∈ S := by
    intro i
    apply lt_of_le_of_ne (hyT i)
    intro heq
    have hiy : g i y = 0 := (mul_eq_zero.mp heq.symm).resolve_left (hx i)
    exact hfy.ne' (hzero y ⟨i, hiy⟩)
  refine ⟨y, ?_, hmax.isLocalMax ?_⟩
  · intro i
    rcases mul_pos_iff.mp (hyS i) with hpos | hneg
    · rw [sign_pos hpos.1, sign_pos hpos.2]
    · rw [sign_neg hneg.1, sign_neg hneg.2]
  · exact mem_of_superset (hopen.mem_nhds hyS) (fun z hz i => (hz i).le)

open Polynomial

/-- A decaying, nonnegative objective with precisely the same zeros as `p`. -/
noncomputable def normalizedSquare (p : ℝ[X]) (N : ℕ) : ℝ → ℝ :=
  fun x => p.eval x ^ 2 / (x ^ 2 + 1) ^ N

theorem continuous_normalizedSquare (p : ℝ[X]) (N : ℕ) :
    Continuous (normalizedSquare p N) := by
  exact (p.differentiable.continuous.pow 2).div
    (((continuous_id.pow 2).add continuous_const).pow N)
    (fun x => pow_ne_zero N (by positivity))

theorem normalizedSquare_pos {p : ℝ[X]} {N : ℕ} {x : ℝ} (hx : p.eval x ≠ 0) :
    0 < normalizedSquare p N x := by
  exact div_pos (sq_pos_of_ne_zero hx) (pow_pos (by positivity) _)

theorem tendsto_normalizedSquare {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : Tendsto (normalizedSquare p N) (cocompact ℝ) (𝓝 0) := by
  have hdeg : (p ^ 2).degree < ((X ^ 2 + C 1 : ℝ[X]) ^ N).degree := by
    rw [← natDegree_lt_natDegree_iff (pow_ne_zero 2 hp), natDegree_pow,
      natDegree_pow, natDegree_X_pow_add_C]
    omega
  have he : (fun x : ℝ => (p ^ 2).eval x / (((X ^ 2 + C 1 : ℝ[X]) ^ N).eval x)) =
      normalizedSquare p N := by
    funext x
    simp [normalizedSquare]
  rw [← he, cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · exact (p ^ 2).div_tendsto_atBot_zero_of_degree_lt ((X ^ 2 + C 1) ^ N) hdeg
  · exact (p ^ 2).div_tendsto_atTop_zero_of_degree_lt ((X ^ 2 + C 1) ^ N) hdeg

/-- The numerator of the derivative, after removing factors that are everywhere positive. -/
noncomputable def criticalPoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  (X ^ 2 + 1) * p.derivative - C (N : ℝ) * (X * p)

theorem coeff_criticalPoly (p : ℝ[X]) (N : ℕ) :
    (criticalPoly p N).coeff (p.natDegree + 1) =
      ((p.natDegree : ℝ) - N) * p.leadingCoeff := by
  have hz : p.derivative.coeff (p.natDegree + 1) = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  simp only [criticalPoly, add_mul, one_mul, coeff_sub, coeff_add, coeff_C_mul,
    coeff_X_mul, hz, add_zero]
  cases hn : p.natDegree with
  | zero =>
    simp [coeff_X_pow_mul', ← coeff_natDegree, hn]
  | succ n =>
    rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul, coeff_derivative]
    rw [← coeff_natDegree, hn]
    push_cast
    ring

theorem criticalPoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : criticalPoly p N ≠ 0 := by
  intro hz
  have hcoef := coeff_criticalPoly p N
  rw [hz, coeff_zero] at hcoef
  have hn : (p.natDegree : ℝ) - N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne)
  exact mul_ne_zero hn (leadingCoeff_ne_zero.mpr hp) hcoef.symm

theorem eval_mul_criticalPoly_eq_zero {p : ℝ[X]} {N : ℕ} {x : ℝ}
    (hx : IsLocalMax (normalizedSquare p (N + 1)) x) :
    (p * criticalPoly p (N + 1)).eval x = 0 := by
  have hb : x ^ 2 + 1 ≠ 0 := by positivity
  have hb' := ((hasDerivAt_id x).pow 2).add_const (1 : ℝ)
  have hd := ((p.hasDerivAt x).pow 2).div (hb'.pow (N + 1)) (pow_ne_zero _ hb)
  have he : ((fun y : ℝ => p.eval y) ^ 2 /
      (fun y : ℝ => ((id : ℝ → ℝ) ^ 2) y + 1) ^ (N + 1)) =
        normalizedSquare p (N + 1) := by
    funext y
    simp [normalizedSquare]
  rw [he] at hd
  have hz := hx.deriv_eq_zero
  rw [hd.deriv] at hz
  have hz' := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (pow_ne_zero _ hb))
  have hf : (2 * (x ^ 2 + 1) ^ N) * (p * criticalPoly p (N + 1)).eval x = 0 := by
    simp only [criticalPoly, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C]
    simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.reduceSub, pow_one, mul_one] at hz'
    rw [pow_succ (x ^ 2 + 1) N] at hz'
    convert hz' using 1
    ring
  exact (mul_eq_zero.mp hf).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero N hb))

/-- Roots of this polynomial sample every sign region of a finite nonzero family. -/
noncomputable def samplePoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  p * criticalPoly p (N + 1)

theorem samplePoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree ≤ N) : samplePoly p N ≠ 0 :=
  mul_ne_zero hp (criticalPoly_ne_zero hp (by omega))

theorem exists_root_same_sign {ι : Type*} [Fintype ι] (p : ι → ℝ[X])
    (hp : ∀ i, p i ≠ 0) (N : ℕ) (hN : (∏ i, p i).natDegree ≤ N) (x : ℝ) :
    ∃ y ∈ (samplePoly (∏ i, p i) N).roots.toFinset,
      ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval x) := by
  classical
  let P := ∏ i, p i
  change P.natDegree ≤ N at hN
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hsample : samplePoly P N ≠ 0 := samplePoly_ne_zero hP hN
  have hzero : ∀ y, (∃ i, (p i).eval y = 0) → normalizedSquare P (N + 1) y = 0 := by
    rintro y ⟨i, hi⟩
    have hy : P.eval y = 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [normalizedSquare, hy]
  by_cases hx : ∃ i, (p i).eval x = 0
  · obtain ⟨i, hi⟩ := hx
    refine ⟨x, ?_, fun _ => rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    rw [IsRoot, samplePoly, eval_mul]
    apply mul_eq_zero.mpr ∘ Or.inl
    simp only [P, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · have hx' : ∀ i, (p i).eval x ≠ 0 := by simpa using hx
    have hPx : P.eval x ≠ 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx' i)
    obtain ⟨y, hy, hmax⟩ := exists_same_sign_isLocalMax (fun i => (p i).eval)
      (fun i => (p i).differentiable.continuous) (normalizedSquare P (N + 1))
      (continuous_normalizedSquare P (N + 1))
      (tendsto_normalizedSquare hP (by omega)) hzero x hx' (normalizedSquare_pos hPx)
    refine ⟨y, ?_, hy⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    exact eval_mul_criticalPoly_eq_zero hmax

end W863RCF.Helpers

namespace W863RCF.Helpers

open scoped Polynomial
open Polynomial

noncomputable def conditionsOf (s : Finset ParamPoly) (v : s → SignType) : SignConditions :=
  s.attach.toList.map (fun p => (p.1, v p))

theorem meets_conditionsOf (s : Finset ParamPoly) (v : s → SignType) (env : Env) (x : ℝ) :
    meets (conditionsOf s v) env x ↔
      ∀ p : s, SignType.sign ((specialize env p).eval x) = v p := by
  constructor
  · intro h p
    apply h (p.1, v p)
    exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), rfl⟩
  · intro h c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact h p

noncomputable def familyProduct (s : Finset ParamPoly) : ParamPoly := ∏ p ∈ s, p

/-- A uniform sampling polynomial, using the symbolic degree as an upper bound. -/
noncomputable def parameterSample (s : Finset ParamPoly) : ParamPoly :=
  let p := familyProduct s
  p * ((X ^ 2 + 1) * p.derivative - C (p.natDegree + 1 : Coeff) * (X * p))

theorem specialize_familyProduct (s : Finset ParamPoly) (env : Env) :
    specialize env (familyProduct s) = ∏ p : s, specialize env p := by
  rw [Finset.prod_coe_sort]
  exact Polynomial.map_prod (coeffEval env) (fun p => p) s

theorem specialize_parameterSample (s : Finset ParamPoly) (env : Env) :
    specialize env (parameterSample s) =
      samplePoly (specialize env (familyProduct s)) (familyProduct s).natDegree := by
  simp [parameterSample, samplePoly, criticalPoly, specialize, derivative_map]

/-- A finite union over subsets handles coefficients that specialize to zero. -/
theorem signProjection_of_rootQueries (h : HasRootQueries) : HasSignProjection := by
  classical
  intro s v
  have hd : QFDefinable (fun env => ∃ t ∈ s.powerset,
      ∃ x ∈ (specialize env (parameterSample t)).roots.toFinset,
        ∀ p : s, SignType.sign ((specialize env p).eval x) = v p) := by
    apply QFDefinable.exists_finset
    intro t _
    exact (qf_exists_root_meets h (parameterSample t) (conditionsOf s v)).congr
      (fun env => by simp only [meets_conditionsOf])
  apply hd.congr
  intro env
  constructor
  · rintro ⟨t, _, x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    let t := s.filter (fun p => specialize env p ≠ 0)
    have hts : t ⊆ s := Finset.filter_subset _ _
    have ht : ∀ p : t, specialize env p ≠ 0 := fun p =>
      (Finset.mem_filter.mp p.2).2
    have hdegree : (∏ p : t, specialize env p).natDegree ≤ (familyProduct t).natDegree := by
      rw [← specialize_familyProduct]
      exact natDegree_map_le
    obtain ⟨y, hy, hsign⟩ := exists_root_same_sign (fun p : t => specialize env p)
      ht (familyProduct t).natDegree hdegree x
    refine ⟨t, Finset.mem_powerset.mpr hts, y, ?_, ?_⟩
    · simpa only [specialize_parameterSample, specialize_familyProduct] using hy
    · intro p
      by_cases hp : p.1 ∈ t
      · exact (hsign ⟨p, hp⟩).trans (hx p)
      · have hz : specialize env p = 0 := by
          by_contra hn
          exact hp (Finset.mem_filter.mpr ⟨p.2, hn⟩)
        simpa only [hz, eval_zero, sign_zero] using hx p

/-- The remaining algebraic query theorem suffices for all four benchmark declarations. -/
noncomputable def qeFromQueries (h : HasRootQueries)
    (φ : W863RCF.Formula) :
    W863RCF.Formula :=
  qeFrom (eliminatesOne_of_signProjection (signProjection_of_rootQueries h)) φ

theorem isQF_qeFromQueries (h : HasRootQueries)
    (φ : W863RCF.Formula) : (qeFromQueries h φ).IsQF :=
  isQF_qeFrom (eliminatesOne_of_signProjection (signProjection_of_rootQueries h)) φ

theorem holds_qeFromQueries (h : HasRootQueries)
    (φ : W863RCF.Formula) (env : Env) :
    (qeFromQueries h φ).Holds env ↔ φ.Holds env :=
  holds_qeFrom (eliminatesOne_of_signProjection (signProjection_of_rootQueries h)) φ env

end W863RCF.Helpers

namespace W863RCF

namespace Formula

def tru : Formula := .not .fals

def or (φ ψ : Formula) : Formula := .imp φ.not ψ

def and (φ ψ : Formula) : Formula := (φ.imp ψ.not).not

end Formula

noncomputable def qe (φ : Formula) : Formula :=
  W863RCF.Helpers.qeFromQueries W863RCF.Helpers.hasRootQueries φ

theorem isQF_qe (φ : Formula) : (qe φ).IsQF :=
  W863RCF.Helpers.isQF_qeFromQueries W863RCF.Helpers.hasRootQueries φ

theorem holds_qe (φ : Formula) (env : Nat → ℝ) :
    (qe φ).Holds env ↔ φ.Holds env :=
  W863RCF.Helpers.holds_qeFromQueries W863RCF.Helpers.hasRootQueries φ env

/-- Eliminate the existential quantifier that binds de Bruijn variable zero. -/
noncomputable def projection (φ : Formula) : Formula := qe (.ex φ)

theorem isQF_projection (φ : Formula) : (projection φ).IsQF :=
  isQF_qe (.ex φ)

theorem holds_projection (φ : Formula) (env : Nat → ℝ) :
    (projection φ).Holds env ↔ ∃ x : ℝ, φ.Holds (cons x env) := by
  classical
  rw [projection, holds_qe]
  change (¬ ∀ x : ℝ, ¬ φ.Holds (cons x env)) ↔ ∃ x : ℝ, φ.Holds (cons x env)
  simp only [not_forall, not_not]

end W863RCF

-- W863PolynomialPullback
/- # Real polynomial pullbacks of quantifier-free ordered-ring formulas -/

namespace W863PolynomialPullback

open W863RCF MvPolynomial

variable {σ : Type*}

/-- A finite list of real-coefficient polynomials and a predicate on their signs. -/
def Presented (A : (σ → ℝ) → Prop) : Prop :=
  ∃ k : ℕ, ∃ p : Fin k → MvPolynomial σ ℝ, ∃ accept : (Fin k → SignType) → Prop,
    ∀ x, A x ↔ accept (fun i => SignType.sign (eval x (p i)))

noncomputable def interpret (v : ℕ → MvPolynomial σ ℝ) : Term → MvPolynomial σ ℝ
  | .var i => v i
  | .const z => z
  | .add a b => interpret v a + interpret v b
  | .mul a b => interpret v a * interpret v b
  | .neg a => -interpret v a

theorem eval_interpret (v : ℕ → MvPolynomial σ ℝ) (x : σ → ℝ) (t : Term) :
    eval x (interpret v t) = t.eval (fun i => eval x (v i)) := by
  induction t with
  | var i => rfl
  | const z => exact map_intCast (eval x) z
  | add a b ha hb => exact (map_add (eval x) _ _).trans (congrArg₂ (· + ·) ha hb)
  | mul a b ha hb => exact (map_mul (eval x) _ _).trans (congrArg₂ (· * ·) ha hb)
  | neg a h => exact (map_neg (eval x) _).trans (congrArg Neg.neg h)

theorem Presented.congr {A B : (σ → ℝ) → Prop} (hA : Presented A) (h : ∀ x, A x ↔ B x) :
    Presented B := by
  obtain ⟨k, p, accept, hp⟩ := hA
  exact ⟨k, p, accept, fun x => (h x).symm.trans (hp x)⟩

theorem Presented.imp {A B : (σ → ℝ) → Prop} (hA : Presented A) (hB : Presented B) :
    Presented (fun x => A x → B x) := by
  obtain ⟨m, p, a, hp⟩ := hA
  obtain ⟨n, q, b, hq⟩ := hB
  refine ⟨m + n, Fin.append p q,
    fun z => a (fun i => z (Fin.castAdd n i)) → b (fun i => z (Fin.natAdd m i)), ?_⟩
  intro x
  simpa only [Fin.append_left, Fin.append_right] using imp_congr (hp x) (hq x)

/-- Specializing free variables to arbitrary real polynomials preserves a finite sign description. -/
theorem qf_pullback (v : ℕ → MvPolynomial σ ℝ) (φ : Formula) (hφ : φ.IsQF) :
    Presented (fun x => φ.Holds (fun i => eval x (v i))) := by
  induction φ with
  | lt a b =>
    refine ⟨1, fun _ => interpret v a - interpret v b, fun z => z 0 = -1, ?_⟩
    intro x
    simp only [Formula.Holds, sign_eq_neg_one_iff, map_sub, eval_interpret, sub_neg]
  | eq a b =>
    refine ⟨1, fun _ => interpret v a - interpret v b, fun z => z 0 = 0, ?_⟩
    intro x
    simp only [Formula.Holds, sign_eq_zero_iff, map_sub, eval_interpret, sub_eq_zero]
  | fals => exact ⟨0, Fin.elim0, fun _ => False, fun _ => Iff.rfl⟩
  | imp a b ha hb => exact (ha hφ.1).imp (hb hφ.2)
  | all _ _ => exact False.elim hφ

theorem pullback (v : ℕ → MvPolynomial σ ℝ) (φ : Formula) :
    Presented (fun x => φ.Holds (fun i => eval x (v i))) :=
  (qf_pullback v (qe φ) (isQF_qe φ)).congr fun x => holds_qe φ (fun i => eval x (v i))

end W863PolynomialPullback

-- W863PlanePresentation
/- Compare the projector model with the usual projective quotient of a complex
linear subspace. The nonzero diagonal charts have explicit representatives given
by columns of the projector. -/

namespace W863PlanePresentation

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1 W863LinearPlanes

variable {n : ℕ} (W : Submodule ℂ (Coordinates n))

abbrev NonzeroVectors := {w : W // w ≠ 0}

theorem coe_ne_zero (u : NonzeroVectors W) : ((u.1 : W) : Coordinates n) ≠ 0 :=
  fun h => u.2 (Subtype.ext h)

noncomputable def vectorProjector (u : NonzeroVectors W) : projectivize W :=
  ⟨projPt (u.1 : Coordinates n), u.1, u.1.property, coe_ne_zero W u, rfl⟩

theorem vectorProjector_scale (a b : NonzeroVectors W) (t : ℂ) (h : a.val = t • b.val) :
    vectorProjector W a = vectorProjector W b := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact a.2 (h.trans (zero_smul ℂ b.val))
  apply Subtype.ext
  apply (projPt_eq_iff (coe_ne_zero W a) (coe_ne_zero W b)).mpr
  exact ⟨t, ht, fun i => congrArg (fun z : W => (z : Coordinates n) i) h⟩

/-- The registered projector gives the canonical quotient map on projective points. -/
noncomputable def toProjector : Projectivization ℂ W → projectivize W :=
  Projectivization.lift (vectorProjector W) (vectorProjector_scale W)

theorem toProjector_mk (w : W) (hw : w ≠ 0) :
    toProjector W (Projectivization.mk ℂ w hw) = vectorProjector W ⟨w, hw⟩ := rfl

theorem toProjector_bijective : Function.Bijective (toProjector W) := by
  constructor
  · intro p q
    induction p using Projectivization.ind with
    | h u hu =>
      induction q using Projectivization.ind with
      | h v hv =>
        intro h
        have he : projPt (u : Coordinates n) = projPt (v : Coordinates n) :=
          congrArg Subtype.val h
        obtain ⟨t, _, htu⟩ := (projPt_eq_iff (coe_ne_zero W ⟨u, hu⟩)
          (coe_ne_zero W ⟨v, hv⟩)).mp he
        apply (Projectivization.mk_eq_mk_iff' ℂ u v hu hv).mpr
        exact ⟨t, Subtype.ext (funext fun i => (htu i).symm)⟩
  · rintro ⟨x, z, hzW, hz, hx⟩
    let w : W := ⟨z, hzW⟩
    have hw : w ≠ 0 := fun hn => hz (congrArg Subtype.val hn)
    exact ⟨Projectivization.mk ℂ w hw, Subtype.ext hx⟩

noncomputable def projectorEquiv : Projectivization ℂ W ≃ projectivize W :=
  Equiv.ofBijective (toProjector W) (toProjector_bijective W)

def column (M : HSpace n) (j : Fin (n + 1)) : Coordinates n := fun i => M (i, j)

theorem column_projPt (z : Coordinates n) (j : Fin (n + 1)) :
    column (projPt z) j = (star (z j) / (∑ i, z i * star (z i))) • z := by
  funext i
  change z i * star (z j) / _ = (_ / _) * z i
  simp only [div_eq_mul_inv]
  ring

theorem column_mem (x : projectivize W) (j : Fin (n + 1)) : column x.val j ∈ W := by
  obtain ⟨z, hzW, _, hx⟩ := x.property
  rw [← hx, column_projPt]
  exact W.smul_mem _ hzW

theorem exists_chart (x : projectivize W) : ∃ j : Fin (n + 1), x.val (j, j) ≠ 0 := by
  obtain ⟨z, _, hz, hx⟩ := x.property
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  refine ⟨j, ?_⟩
  rw [← hx]
  exact div_ne_zero (mul_ne_zero hj (star_ne_zero.mpr hj)) (sum_mul_star_ne_zero hz)

theorem column_ne_zero (x : projectivize W) (j : Fin (n + 1)) (hj : x.val (j, j) ≠ 0) :
    column x.val j ≠ 0 := fun h => hj (congrFun h j)

theorem projPt_column (x : projectivize W) (j : Fin (n + 1)) (hj : x.val (j, j) ≠ 0) :
    projPt (column x.val j) = x.val := by
  obtain ⟨z, _, hz, hx⟩ := x.property
  have hzj : z j ≠ 0 := by
    intro he
    apply hj
    rw [← hx]
    simp [projPt, he]
  refine Eq.trans ?_ hx
  apply (projPt_eq_iff (column_ne_zero W x j hj) hz).mpr
  refine ⟨star (z j) / (∑ i, z i * star (z i)),
    div_ne_zero (star_ne_zero.mpr hzj) (sum_mul_star_ne_zero hz), ?_⟩
  exact fun i => congrFun ((congrArg (fun M => column M j) hx.symm).trans (column_projPt z j)) i

/-- On the j-th nonzero diagonal chart, the j-th column is a nonzero representative. -/
noncomputable def chartRepresentative (x : projectivize W) (j : Fin (n + 1))
    (hj : x.val (j, j) ≠ 0) : NonzeroVectors W :=
  ⟨⟨column x.val j, column_mem W x j⟩,
    fun h => column_ne_zero W x j hj (congrArg Subtype.val h)⟩

theorem vectorProjector_chart (x : projectivize W) (j : Fin (n + 1)) (hj : x.val (j, j) ≠ 0) :
    vectorProjector W (chartRepresentative W x j hj) = x :=
  Subtype.ext (projPt_column W x j hj)

end W863PlanePresentation

-- W863ProjectorSupport
/- Recover a single algebraic support from sign presentations of thin
coordinate projections of projector columns. Different parameter values
may require different nonzero columns. Multiplying their finitely many
relations handles all pivot choices simultaneously. -/
namespace W863ProjectorSupport

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863PlanePresentation
open W863RealConeParameters W863PolynomialPullback
open scoped BigOperators

variable {n j : ℕ} {ι : Type*} {X : Set (HSpace n)}

/-- One nonzero polynomial per tuple per fixed column suffices, even if
the choice of nonzero column changes at every parameter value. -/
theorem support_of_column_relations [Nonempty ι] (f : ι → HSpace n)
    (alg : ProjAlg n X) (inside : ∀ t, f t ∈ X)
    (relations : ∀ (p : Fin (n+1)) (a : Fin (j+1+1) ↪ Bool × Fin (n+1)),
      ∃ q : MvPolynomial (Fin (j+1+1)) ℝ, q ≠ 0 ∧
        ∀ x ∈ tupleImage (fun t => column (f t) p) a, MvPolynomial.eval x q = 0) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range f ⊆ Y := by
  classical
  let W : Submodule ℂ (Coordinates n) := ⊤
  have full (t : ι) : f t ∈ projectivize W := by
    obtain ⟨P,_,describes⟩ := alg
    obtain ⟨z,hz,eqn,_⟩ := (describes _).mp (inside t)
    exact ⟨z, by trivial, hz, eqn⟩
  let x (t : ι) : projectivize W := ⟨f t,full t⟩
  choose pivot active using fun t => exists_chart W (x t)
  let z (t : ι) := column (f t) (pivot t)
  have nz (t : ι) : z t ≠ 0 := column_ne_zero W (x t) (pivot t) (active t)
  have recovers (t : ι) : projPt (z t) = f t := projPt_column W (x t) (pivot t) (active t)
  have rel (a : Fin (j+1+1) ↪ Bool × Fin (n+1)) :
      ∃ q : MvPolynomial (Fin (j+1+1)) ℝ, q ≠ 0 ∧
        ∀ x ∈ tupleImage z a, MvPolynomial.eval x q = 0 := by
    choose q nonzero vanishes using fun p => relations p a
    refine ⟨∏ p, q p, Finset.prod_ne_zero_iff.mpr (fun p _ => nonzero p), ?_⟩
    rintro y ⟨u,rfl⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (pivot u.1))
      (vanishes (pivot u.1) _ ⟨u,rfl⟩)
  obtain ⟨Y,sub,small,contains⟩ := support_of_real_relations z nz alg
    (fun t => (recovers t).symm ▸ inside t) rel
  exact ⟨Y,sub,small,fun _ hy => by
    obtain ⟨t,rfl⟩ := hy
    exact (recovers t) ▸ contains t⟩

/-- A finite sign presentation and empty interior mechanically supply each
relation. Real scalars suffice to obtain the registered complex bound. -/
theorem support_of_thin_columns [Nonempty ι] (f : ι → HSpace n)
    (alg : ProjAlg n X) (inside : ∀ t, f t ∈ X)
    (presented : ∀ (p : Fin (n+1)) (a : Fin (j+1+1) ↪ Bool × Fin (n+1)),
      Presented (fun x => x ∈ tupleImage (fun t => column (f t) p) a))
    (thin : ∀ (p : Fin (n+1)) (a : Fin (j+1+1) ↪ Bool × Fin (n+1)),
      interior (tupleImage (fun t => column (f t) p) a) = ∅) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range f ⊆ Y := by
  apply support_of_column_relations f alg inside
  intro p a
  obtain ⟨k,P,accept,desc⟩ := presented p a
  exact W863ThinPolynomial.relation_of_empty_interior P accept _ desc (thin p a)

end W863ProjectorSupport

-- W863PolynomialProjection
/- # One-coordinate projection of finite real polynomial sign descriptions

Each coefficient of a univariate test is itself a polynomial in the remaining
coordinates. A separate free variable holds its value while the bound variable
ranges over the real line. This also allows arbitrary real coefficients. -/

namespace W863PolynomialProjection

open W863RCF W863RCF.Helpers W863PolynomialPullback MvPolynomial

variable {σ : Type*} {k : ℕ}

private noncomputable def coefficients (p : Fin k → Polynomial (MvPolynomial σ ℝ)) (t : ℕ) :
    MvPolynomial σ ℝ :=
  if h : t.unpair.1 < k then (p ⟨t.unpair.1, h⟩).coeff t.unpair.2 else 0

private theorem coefficients_pair (p : Fin k → Polynomial (MvPolynomial σ ℝ)) (i : Fin k)
    (d : ℕ) : coefficients p (Nat.pair i.val d) = (p i).coeff d := by
  simp [coefficients, Nat.unpair_pair, i.isLt]

private def variablePow : ℕ → Term
  | 0 => .const 1
  | d + 1 => .mul (variablePow d) (.var 0)

private theorem eval_variablePow (env : ℕ → ℝ) (d : ℕ) :
    (variablePow d).eval env = env 0 ^ d := by
  induction d with
  | zero => simp [variablePow, Term.eval]
  | succ d ih => simp only [variablePow, Term.eval, ih, pow_succ]

/-- The sum of the first d monomials in a coefficient-indexed polynomial. -/
private def polynomialTerm (i : ℕ) : ℕ → Term
  | 0 => .const 0
  | d + 1 => .add (polynomialTerm i d)
      (.mul (.var (Nat.pair i d + 1)) (variablePow d))

private theorem eval_polynomialTerm (p : Fin k → Polynomial (MvPolynomial σ ℝ)) (i : Fin k)
    (d : ℕ) (x : σ → ℝ) (y : ℝ) :
    (polynomialTerm i.val d).eval (cons y (fun t => eval x (coefficients p t))) =
      ∑ a ∈ Finset.range d, eval x ((p i).coeff a) * y ^ a := by
  induction d with
  | zero => simp [polynomialTerm, Term.eval]
  | succ d ih =>
    simp only [polynomialTerm, Term.eval, ih, eval_variablePow, cons, coefficients_pair,
      Finset.sum_range_succ]

private theorem eval_fiberTerm (P : Fin k → MvPolynomial (Option σ) ℝ) (i : Fin k)
    (x : σ → ℝ) (y : ℝ) :
    let p := fun j => optionEquivLeft ℝ σ (P j)
    (polynomialTerm i.val ((p i).natDegree + 1)).eval
      (cons y (fun t => eval x (coefficients p t))) =
      eval (fun j => j.elim y x) (P i) := by
  dsimp only
  rw [eval_polynomialTerm, optionEquivLeft_elim_eval, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range]

private theorem term_sign (t : Term) (s : SignType) :
    QFDefinable (fun a => SignType.sign (t.eval a) = s) := by
  cases s with
  | zero =>
    exact (QFDefinable.of_formula (.eq t (.const 0)) trivial).congr fun a => by
      simp [Formula.Holds, Term.eval, sign_eq_zero_iff]
  | neg =>
    exact (QFDefinable.of_formula (.lt t (.const 0)) trivial).congr fun a => by
      simp [Formula.Holds, Term.eval, sign_eq_neg_one_iff]
  | pos =>
    exact (QFDefinable.of_formula (.lt (.const 0) t) trivial).congr fun a => by
      simp [Formula.Holds, Term.eval, sign_eq_one_iff]

private theorem sign_table (t : Fin k → Term) (accept : (Fin k → SignType) → Prop) :
    QFDefinable (fun a => accept (fun i => SignType.sign ((t i).eval a))) := by
  classical
  have table : QFDefinable (fun a => ∃ v : Fin k → SignType,
      accept v ∧ ∀ i, SignType.sign ((t i).eval a) = v i) :=
    QFDefinable.exists_finite _ fun v => (QFDefinable.constant (accept v)).and
      (QFDefinable.forall_finite _ fun i => term_sign (t i) (v i))
  apply table.congr
  intro a
  constructor
  · rintro ⟨v, hv, he⟩
    exact (funext he).symm ▸ hv
  · intro h
    exact ⟨_, h, fun _ => rfl⟩

/-- Project one real coordinate from a finite family of polynomial sign tests.
The coefficient ring is ℝ and the remaining coordinate type is arbitrary. -/
theorem exists_coordinate {A : (Option σ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∃ y : ℝ, A (fun j => j.elim y x)) := by
  obtain ⟨k, P, accept, ha⟩ := hA
  let p := fun i => optionEquivLeft ℝ σ (P i)
  let t := fun i : Fin k => polynomialTerm i.val ((p i).natDegree + 1)
  obtain ⟨φ, _, hφ⟩ := sign_table t accept
  apply (qf_pullback (coefficients p) (projection φ) (isQF_projection φ)).congr
  intro x
  rw [holds_projection]
  apply exists_congr
  intro y
  refine (hφ _).trans (Iff.trans ?_ (ha _).symm)
  have h (i : Fin k) : (t i).eval (cons y (fun j => eval x (coefficients p j))) =
      eval (fun j => j.elim y x) (P i) := eval_fiberTerm P i x y
  simp only [h]

private theorem complement {B : (σ → ℝ) → Prop} (hB : Presented B) :
    Presented (fun x => ¬ B x) := by
  obtain ⟨l, P, accept, h⟩ := hB
  exact ⟨l, P, fun z => ¬ accept z, fun x => not_congr (h x)⟩

/-- Universal real quantification over the same coordinate. -/
theorem forall_coordinate {A : (Option σ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∀ y : ℝ, A (fun j => j.elim y x)) := by
  classical
  apply (complement (exists_coordinate (complement hA))).congr
  intro x
  simp only [not_exists, not_not]

end W863PolynomialProjection

-- W863PolynomialClosure
/- # Finite-coordinate operations on real polynomial sign descriptions -/

namespace W863PolynomialClosure

open W863PolynomialPullback MvPolynomial

variable {σ τ : Type*}

theorem preimage {A : (σ → ℝ) → Prop} (hA : Presented A)
    (v : σ → MvPolynomial τ ℝ) :
    Presented (fun x => A (fun i => eval x (v i))) := by
  obtain ⟨k, p, accept, h⟩ := hA
  refine ⟨k, fun i => bind₁ v (p i), accept, fun x => ?_⟩
  have comp (j : Fin k) : eval x (bind₁ v (p j)) = eval (fun i => eval x (v i)) (p j) :=
    eval₂Hom_bind₁ (RingHom.id ℝ) x v (p j)
  simpa only [comp] using h (fun i => eval x (v i))

theorem constant (b : Prop) : Presented (fun _ : σ → ℝ => b) :=
  ⟨0, Fin.elim0, fun _ => b, fun _ => Iff.rfl⟩

theorem negate {A : (σ → ℝ) → Prop} (h : Presented A) : Presented (fun x => ¬ A x) := by
  obtain ⟨k, p, a, h⟩ := h
  exact ⟨k, p, fun z => ¬ a z, fun x => not_congr (h x)⟩

theorem conjunction {A B : (σ → ℝ) → Prop} (ha : Presented A) (hb : Presented B) :
    Presented (fun x => A x ∧ B x) := by
  classical
  exact (negate (ha.imp (negate hb))).congr fun _ => by tauto

theorem disjunction {A B : (σ → ℝ) → Prop} (ha : Presented A) (hb : Presented B) :
    Presented (fun x => A x ∨ B x) := by
  classical
  exact ((negate ha).imp hb).congr fun _ => by tauto

theorem all_finset {ι : Type*} (s : Finset ι) (B : ι → (σ → ℝ) → Prop)
    (h : ∀ i ∈ s, Presented (B i)) : Presented (fun x => ∀ i ∈ s, B i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (constant True).congr fun _ => by simp
  | @insert i s hi ih =>
    exact (conjunction (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr fun _ => by simp

theorem all_finite {ι : Type*} [Fintype ι] (B : ι → (σ → ℝ) → Prop)
    (h : ∀ i, Presented (B i)) : Presented (fun x => ∀ i, B i x) :=
  (all_finset Finset.univ B (fun i _ => h i)).congr fun _ => by simp

theorem equal (p q : MvPolynomial σ ℝ) :
    Presented (fun x => eval x p = eval x q) := by
  refine ⟨1, fun _ => p - q, fun z => z 0 = 0, fun x => ?_⟩
  simp only [sign_eq_zero_iff, map_sub, sub_eq_zero]

theorem le (p q : MvPolynomial σ ℝ) :
    Presented (fun x => eval x p ≤ eval x q) := by
  refine ⟨1, fun _ => q - p, fun z => z 0 ≠ -1, fun x => ?_⟩
  simp only [map_sub]
  have hs : SignType.sign (eval x q - eval x p) = -1 ↔ eval x q < eval x p := by
    rw [sign_eq_neg_one_iff, sub_neg]
  exact not_lt.symm.trans (not_congr hs).symm

/-- Vary the coordinates in a finite set while fixing the others. -/
theorem exists_updates (s : Finset σ) {A : (σ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x => ∃ y, (∀ i ∉ s, y i = x i) ∧ A y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply hA.congr
    intro x
    constructor
    · exact fun hx => ⟨x, fun _ _ => rfl, hx⟩
    · rintro ⟨y, hy, ha⟩
      exact (funext fun i => hy i (by simp)) ▸ ha
  | @insert i s hi ih =>
    let v (j : σ) : MvPolynomial (Option σ) ℝ := if j = i then X none else X (some j)
    have one := W863PolynomialProjection.exists_coordinate (preimage ih v)
    apply one.congr
    intro x
    constructor
    · rintro ⟨b, y, hy, ha⟩
      refine ⟨y, fun j hj => ?_, ha⟩
      have hs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      have hji : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      simpa [v, hji] using hy j hs
    · rintro ⟨y, hy, ha⟩
      refine ⟨y i, y, fun j hj => ?_, ha⟩
      by_cases hji : j = i
      · subst j
        simp [v]
      · simpa [v, hji] using hy j (by simp [hji, hj])

/-- Existential projection of a whole arbitrary finite block of real coordinates. -/
theorem exists_finiteCoordinates [Fintype τ] {A : (σ ⊕ τ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∃ y : τ → ℝ, A (Sum.elim x y)) := by
  classical
  let s : Finset (σ ⊕ τ) := Finset.univ.image Sum.inr
  let v : σ ⊕ τ → MvPolynomial σ ℝ := Sum.elim X (fun _ => 0)
  apply (preimage (exists_updates s hA) v).congr
  intro x
  constructor
  · rintro ⟨u, hu, ha⟩
    refine ⟨fun j => u (.inr j), ?_⟩
    have fixed (i : σ) : u (.inl i) = x i := by
      simpa [v] using hu (.inl i) (by simp [s])
    have eqn : u = Sum.elim x (fun j => u (.inr j)) := by
      funext j
      cases j with
      | inl i => exact fixed i
      | inr _ => rfl
    exact eqn ▸ ha
  · rintro ⟨y, ha⟩
    refine ⟨Sum.elim x y, ?_, ha⟩
    intro j hj
    cases j with
    | inl i => simp [v]
    | inr i => exact False.elim (hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem forall_finiteCoordinates [Fintype τ] {A : (σ ⊕ τ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∀ y : τ → ℝ, A (Sum.elim x y)) := by
  classical
  apply (negate (exists_finiteCoordinates (negate hA))).congr
  intro x
  simp only [not_exists, not_not]

end W863PolynomialClosure

-- W863QuadraticRemainder
/- A uniform first-order Taylor remainder on a compact convex set. Two
applications of the convex mean value inequality suffice for a vector-valued
map. The target need not be finite-dimensional. -/

namespace W863QuadraticRemainder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a compact convex set a C² map has a uniform quadratic remainder. -/
theorem compact_convex (r : E → F) (hr : ContDiff ℝ 2 r)
    {K : Set E} (compact : IsCompact K) (convex : Convex ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖r y - r x - (fderiv ℝ r x) (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have first : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by decide)
  have second : Continuous (fun z => ‖fderiv ℝ (fderiv ℝ r) z‖) :=
    (first.continuous_fderiv one_ne_zero).norm
  obtain ⟨b, hb⟩ := compact.bddAbove_image second.continuousOn
  let C : ℝ := max 1 b
  have pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bound (z : E) (hz : z ∈ K) : ‖fderiv ℝ (fderiv ℝ r) z‖ ≤ C :=
    (hb ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  refine ⟨C, pos, ?_⟩
  intro x hx y hy
  let D := K ∩ Metric.closedBall x ‖y - x‖
  have convexD : Convex ℝ D := convex.inter (convex_closedBall x _)
  have xD : x ∈ D := ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have yD : y ∈ D := ⟨hy, Metric.mem_closedBall.mpr (by simp only [dist_eq_norm, le_refl])⟩
  have oscillation (z : E) (hz : z ∈ D) :
      ‖fderiv ℝ r z - fderiv ℝ r x‖ ≤ C * ‖y - x‖ := by
    have hz' : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp hz.2)
    exact (convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => first.differentiable one_ne_zero w) bound hx hz.1).trans
        (mul_le_mul_of_nonneg_left hz' pos.le)
  calc
    ‖r y - r x - (fderiv ℝ r x) (y - x)‖ ≤ (C * ‖y - x‖) * ‖y - x‖ :=
      convexD.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
        (fun z _ => hr.differentiable (by decide) z) oscillation xD yD
    _ = C * ‖y - x‖ ^ 2 := by rw [pow_two, mul_assoc]

/-- The constant depends only on the map and the fixed closed ball. -/
theorem closedBall [FiniteDimensional ℝ E] (r : E → F) (hr : ContDiff ℝ 2 r)
    (center : E) (radius : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall center radius,
      ∀ y ∈ Metric.closedBall center radius,
        ‖r y - r x - (fderiv ℝ r x) (y - x)‖ ≤ C * ‖y - x‖ ^ 2 :=
  compact_convex r hr (isCompact_closedBall center radius) (convex_closedBall center radius)

end W863QuadraticRemainder

-- W863NearestPoints
/- Nearest points to a smooth neighborhood retract. Fermat's theorem
annihilates the first-order tangent term. A uniform quadratic remainder
then bounds the normal component of each chord, giving uniqueness and a
two-Lipschitz estimate for nearest points sufficiently close to the set. -/
namespace W863NearestPoints

open Set Filter Metric
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}

/-- Distance minimization in the ambient inner-product norm. -/
def Nearest (X : Set E) (u x : E) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, dist u x ≤ dist u y

omit [InnerProductSpace ℝ E] in
theorem exists_nearest (compact : IsCompact X) (nonempty : X.Nonempty) (u : E) :
    ∃ x, Nearest X u x := by
  obtain ⟨x, hx, distance⟩ := compact.exists_infDist_eq_dist nonempty u
  exact ⟨x, hx, fun y hy => distance.symm.le.trans (infDist_le_dist_of_mem hy)⟩

theorem normal {u x : E} {r : E → E} {D : E →L[ℝ] E}
    (minimizes : Nearest X u x) (fixes : r x = x) (nearby : ∀ᶠ z in 𝓝 x, r z ∈ X)
    (derivative : HasFDerivAt r D x) (v : E) : ⟪u-x, D v⟫_ℝ = 0 := by
  have minimum : IsLocalMin (fun z => ‖r z - u‖ ^ 2) x := by
    filter_upwards [nearby] with z hz
    have d := minimizes.2 _ hz
    rw [dist_comm u x, dist_comm u (r z), dist_eq_norm, dist_eq_norm] at d
    rw [fixes]
    exact pow_le_pow_left₀ (norm_nonneg _) d 2
  have zero := minimum.hasFDerivAt_eq_zero ((derivative.sub_const u).norm_sq)
  have value := DFunLike.congr_fun zero v
  have twice : 2 * ⟪x-u, D v⟫_ℝ = 0 := by
    simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, zero_apply, fixes] at value
    linarith only [value]
  rw [inner_sub_left] at twice ⊢
  linarith

theorem normal_chord {u x y : E} {D : E →L[ℝ] E} {C : ℝ}
    (normalAt : ∀ v, ⟪u-x, D v⟫_ℝ = 0)
    (error : ‖y-x-D (y-x)‖ ≤ C * ‖y-x‖^2) :
    ⟪u-x,y-x⟫_ℝ ≤ (‖u-x‖ * C) * ‖y-x‖^2 := by
  calc
    ⟪u-x,y-x⟫_ℝ = ⟪u-x,y-x-D (y-x)⟫_ℝ := by
      symm
      rw [inner_sub_right, normalAt, sub_zero]
    _ ≤ ‖u-x‖ * ‖y-x-D (y-x)‖ := real_inner_le_norm _ _
    _ ≤ ‖u-x‖ * (C * ‖y-x‖^2) := mul_le_mul_of_nonneg_left error (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- For two nearest points sufficiently close to their query points,
the chord bounds give a two-Lipschitz estimate. Equal query points
therefore have equal nearest points. -/
theorem distance_le_twice {u v x y : E}
    (first : ⟪u-x,y-x⟫_ℝ ≤ (1/4 : ℝ) * ‖y-x‖^2)
    (second : ⟪v-y,x-y⟫_ℝ ≤ (1/4 : ℝ) * ‖x-y‖^2) :
    dist x y ≤ 2 * dist u v := by
  rw [norm_sub_rev y x] at first
  rw [dist_eq_norm, dist_eq_norm]
  by_cases equal : x = y
  · subst y
    simp
  have pos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr equal)
  have decomposition : u-v = (u-x) + (x-y) - (v-y) := by abel
  have reverseChord : y-x = -(x-y) := by abel
  have identity : ⟪u-v,x-y⟫_ℝ =
      -⟪u-x,y-x⟫_ℝ + ‖x-y‖^2 - ⟪v-y,x-y⟫_ℝ := by
    rw [decomposition, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq,
      reverseChord, inner_neg_right, neg_neg]
  have cauchy := real_inner_le_norm (u-v) (x-y)
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [first, second, identity, cauchy]

/-- A compact nonempty smooth neighborhood retract has positive reach.
The chosen nearest-point map has a global distance estimate on one open
tube. Outside the tube only minimization is asserted. -/
theorem tube_projection [FiniteDimensional ℝ E] (compact : IsCompact X) (nonempty : X.Nonempty)
    {r : E → E} (smooth : ContDiff ℝ 2 r) (fixes : ∀ x ∈ X, r x = x)
    {U : Set E} (openU : IsOpen U) (inside : X ⊆ U) (maps : MapsTo r U X) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : E → E,
      (∀ u, Nearest X u (p u)) ∧ (∀ x ∈ X, p x = x) ∧
      (∀ u, infDist u X < δ → ∀ x, Nearest X u x ↔ x = p u) ∧
      ∀ u v, infDist u X < δ → infDist v X < δ → dist (p u) (p v) ≤ 2 * dist u v := by
  classical
  obtain ⟨radius, contains⟩ := compact.isBounded.subset_closedBall (0 : E)
  obtain ⟨C, positive, taylor⟩ := W863QuadraticRemainder.closedBall r smooth (0 : E) radius
  let δ := (1/4 : ℝ) / C
  have positiveδ : 0 < δ := div_pos (by norm_num) positive
  have exact_distance (u x : E) (h : Nearest X u x) : dist u x = infDist u X := by
    obtain ⟨y,hy,he⟩ := compact.exists_infDist_eq_dist nonempty u
    exact le_antisymm ((h.2 y hy).trans he.symm.le) (infDist_le_dist_of_mem h.1)
  have estimate (u x y : E) (h : Nearest X u x) (hy : y ∈ X) (near : infDist u X < δ) :
      ⟪u-x,y-x⟫_ℝ ≤ (1/4 : ℝ) * ‖y-x‖^2 := by
    have localMap : ∀ᶠ z in 𝓝 x, r z ∈ X := by
      filter_upwards [openU.mem_nhds (inside h.1)] with z hz
      exact maps hz
    have derivative := (smooth.differentiable (by decide) x).hasFDerivAt
    have normalAt := normal h (fixes x h.1) localMap derivative
    have error := taylor x (contains h.1) y (contains hy)
    rw [fixes x h.1, fixes y hy] at error
    have size : ‖u-x‖ * C ≤ 1/4 := by
      apply (le_div_iff₀ positive).mp
      rw [← dist_eq_norm, exact_distance u x h]
      exact near.le
    exact (normal_chord normalAt error).trans (mul_le_mul_of_nonneg_right size (sq_nonneg _))
  choose p hp using fun u => exists_nearest compact nonempty u
  refine ⟨δ, positiveδ, p, hp, ?_, ?_, ?_⟩
  · intro x hx
    apply dist_eq_zero.mp
    rw [dist_comm, exact_distance x (p x) (hp x), infDist_zero_of_mem hx]
  · intro u near x
    constructor
    · intro hx
      have close := distance_le_twice (estimate u x (p u) hx (hp u).1 near)
        (estimate u (p u) x (hp u) hx.1 near)
      apply dist_eq_zero.mp
      exact le_antisymm (by simpa only [dist_self, mul_zero] using close) dist_nonneg
    · rintro rfl
      exact hp u
  · intro u v hu hv
    exact distance_le_twice (estimate u (p u) (p v) (hp u) (hp v).1 hu)
      (estimate v (p v) (p u) (hp v) (hp u).1 hv)

end W863NearestPoints

-- W863CompactRetraction
/- Globalizing local smooth retractions of a compact subset of a vector space. -/
namespace W863CompactRetraction

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a local retraction to a smooth ambient map. It fixes all of X and
sends a neighborhood of the chosen center into X. -/
theorem cutoff_patch [FiniteDimensional ℝ E] {X V : Set E} {p : E} (hV : IsOpen V)
    (hp : p ∈ V) (r : E → E) (hr : ContDiffOn ℝ ∞ r V) (into : MapsTo r V X)
    (fixes : ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ y ∈ X, F y = y) ∧
      ∀ᶠ y in 𝓝 p, F y ∈ X := by
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
  let χ : ContDiffBump p := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let F : E → E := fun y => y + χ y • (r y - y)
  have off (y : E) (hy : y ∉ closedBall p a) : F y = y := by
    have hz : χ y = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hy))
    simp only [F, hz, zero_smul, add_zero]
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ V
    · exact contDiffAt_id.add (χ.contDiff.contDiffAt.smul
        ((hr.contDiffAt (hV.mem_nhds hy)).sub contDiffAt_id))
    · have hclosed : y ∉ closedBall p a := fun h => hy (hball h)
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hclosed] with z hz
      exact off z hz
  · intro y hy
    by_cases hv : y ∈ V
    · simp only [F, fixes y hv hy, sub_self, smul_zero, add_zero]
    · exact off y (fun h => hv (hball h))
  · filter_upwards [χ.eventuallyEq_one, hV.mem_nhds hp] with y hχ hy
    change χ y = 1 at hχ
    have hv : F y = r y := by
      simp only [F, hχ, one_smul]
      abel
    rw [hv]
    exact into hy

/-- For finitely many smooth maps fixing X, compose them in any order.
Near x, a patch that reaches X still reaches it after all earlier and later maps. -/
theorem finite_patches {I : Type*} (X : Set E) (F : I → E → E)
    (smooth : ∀ i, ContDiff ℝ ∞ (F i)) (fixes : ∀ i, ∀ y ∈ X, F i y = y) (s : Finset I) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∀ i ∈ s, ∀ x ∈ X, (∀ᶠ y in 𝓝 x, F i y ∈ X) → ∀ᶠ y in 𝓝 x, R y ∈ X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, contDiff_id, fun _ _ => rfl, by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨R, hr, hfix, hits⟩ := ih
    refine ⟨F i ∘ R, (smooth i).comp hr, ?_, ?_⟩
    · intro y hy
      exact (congrArg (F i) (hfix y hy)).trans (fixes i y hy)
    · intro j hj x hx reach
      rcases Finset.mem_insert.mp hj with hji | hj
      · rw [hji] at reach
        have hnear : ∀ᶠ y in 𝓝 (R x), F i y ∈ X := by rwa [hfix x hx]
        exact hr.continuous.continuousAt hnear
      · filter_upwards [hits j hj x hx reach] with y hy
        change F i (R y) ∈ X
        rwa [fixes i (R y) hy]

/-- Compactness globalizes pointwise local ambient retractions. The resulting
map is smooth on the entire ambient space and retracts an open neighborhood. -/
theorem of_local [FiniteDimensional ℝ E] {X : Set E} (compact : IsCompact X)
    (loc : ∀ p : X, ∃ V : Set E, IsOpen V ∧ p.val ∈ V ∧ ∃ r : E → E,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set E, IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  classical
  have patches (p : X) : ∃ F : E → E, ContDiff ℝ ∞ F ∧
      (∀ y ∈ X, F y = y) ∧ ∀ᶠ y in 𝓝 p.val, F y ∈ X := by
    obtain ⟨V,ho,hp,r,hr,hm,hf⟩ := loc p
    exact cutoff_patch ho hp r hr hm hf
  choose F smooth fixes reaches using patches
  let O (i : X) := interior (F i ⁻¹' X)
  have cover : X ⊆ ⋃ i : X, O i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (reaches ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover O (fun _ => isOpen_interior) cover
  obtain ⟨R,hr,hfix,hits⟩ := finite_patches X F smooth fixes s
  refine ⟨R,hr,hfix,interior (R ⁻¹' X),isOpen_interior,?_,fun _ hy => (interior_subset (s := R ⁻¹' X)) hy⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his,hi⟩ := mem_iUnion.mp hi
  exact mem_interior_iff_mem_nhds.mpr (hits i his x hx (mem_interior_iff_mem_nhds.mp hi))

end W863CompactRetraction

-- W863SmoothChartLift
/- Higher regularity of a continuous lift through an immersion. The projected
chart is locally invertible by the ordinary inverse function theorem on the
chart parameter space. The intrinsic coordinate map of a registered chart is
only assumed continuous. -/

namespace W863SmoothChartLift

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open Filter Set
open scoped Topology ContDiff BigOperators

section Lift

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-order local lift theorem. Only continuity at the base point is
needed to enter the domain of the inverse. A complete chart parameter space
suffices even when the ambient normed space is not complete. -/
theorem contDiffAt_lift {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  let q : P → P := fun u => L (f u)
  have hq : ContDiffAt ℝ r q (v x) := L.contDiff.contDiffAt.comp (v x) hf
  have hid : L.comp (fderiv ℝ f (v x)) =
      (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) (v x) := by
    rw [← hid]
    exact L.hasFDerivAt.comp (v x) (hf.differentiableAt hr).hasFDerivAt
  let inv := hq.localInverse dq hr
  have section_eq : ∀ᶠ y in 𝓝 (v x), inv (q y) = y :=
    (hq.hasStrictFDerivAt' dq hr).eventually_left_inverse
  have point : f (v x) = g x := he.self_of_nhds
  have hi : ContDiffAt ℝ r inv (L (g x)) := by
    rw [← point]
    exact hq.to_localInverse dq hr
  have local_eq : v =ᶠ[𝓝 x] fun y => inv (L (g y)) := by
    filter_upwards [hv section_eq, he] with y hy hey
    change f (v y) = g y at hey
    rw [← hey]
    exact hy.symm
  exact (hi.comp x (L.contDiff.contDiffAt.comp x hg)).congr_of_eventuallyEq local_eq

/-- All orders, including zero. In this formulation the local lift is
continuous on a neighborhood, precisely the zero-order regularity predicate. -/
theorem contDiffAt_lift_all {r : ℕ∞ω} {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContDiffAt ℝ 0 v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hv
  · exact contDiffAt_lift hr hf hg hv.continuousAt he L left

theorem contDiffAt_lift_of_injective [FiniteDimensional ℝ E] {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (inj : Function.Injective (fderiv ℝ f (v x))) : ContDiffAt ℝ r v x := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  exact contDiffAt_lift hr hf hg hv he L left

end Lift

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (sum_mul_star_ne_zero hz))

theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz

/-- In chart dimension one the registered HolLiftInto hypothesis alone gives
real smoothness. Complex differentiability on open subsets of the complex
line upgrades to all orders by the pinned Cauchy integral theorem. -/
theorem projected_curve {n : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace 1)}
    {z : HChartSpace 1 → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace 1} (hp : p ∈ U) (r : ℕ∞ω) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let V := e.symm ⁻¹' U
  have ho : IsOpen V := hl.1.preimage e.symm.continuous
  have he : e p ∈ V := by
    change e.symm (e p) ∈ U
    rwa [e.symm_apply_apply]
  have dz : DifferentiableOn ℂ (z ∘ e.symm) V :=
    hl.2.1.comp e.symm.differentiable.differentiableOn (fun _ h => h)
  have hs : ContDiffOn ℂ r (z ∘ e.symm) V := dz.contDiffOn ho
  have hz : ContDiffAt ℂ r (z ∘ e.symm) (e p) := (hs _ he).contDiffAt (ho.mem_nhds he)
  apply projected_chart hl hp
  simpa [Function.comp_def] using (hz.comp p (e.contDiff.contDiffAt :
    ContDiffAt ℂ r e p)).restrict_scalars ℝ

end W863SmoothChartLift

-- W863ProjectiveCompact
/- Compactness of any algebraic set in the registered projective matrix model.
Intersect the homogeneous affine cone with the unit sphere of the finite
complex coordinate space. Normalization does not change a projector or the
zero locus of a homogeneous polynomial, including in degree zero. -/

namespace W863ProjectiveCompact

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open Set Metric
open scoped ContDiff

variable {n : ℕ}

def zeroLocus (S : Set (MvPolynomial (Fin (n+1)) ℂ)) : Set (Fin (n+1) → ℂ) :=
  {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}

theorem closed_zeroLocus (S : Set (MvPolynomial (Fin (n+1)) ℂ)) : IsClosed (zeroLocus S) := by
  have e : zeroLocus S = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
    ext z
    simp [zeroLocus]
  rw [e]
  exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const

theorem unit_image {X : Set (HSpace n)} (S : Set (MvPolynomial (Fin (n+1)) ℂ))
    (hom : ∀ p ∈ S, ∃ d : ℕ, p.IsHomogeneous d)
    (describes : ∀ x, x ∈ X ↔ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ p ∈ S, MvPolynomial.eval z p = 0) :
    projPt '' (sphere 0 1 ∩ zeroLocus S) = X := by
  ext x
  constructor
  · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
    have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
    exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
  · intro hx
    obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
    let a : ℂ := (‖z‖ : ℂ)⁻¹
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
    have normalized : ‖a • z‖ = 1 := by
      rw [norm_smul]
      simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        inv_mul_cancel₀ hz']
    have hnz : a • z ≠ 0 := smul_ne_zero ha hz
    refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right] using normalized
    · intro p hp
      obtain ⟨d, hd⟩ := hom p hp
      rw [W863SegreClosed.eval_smul hd, hzero p hp, mul_zero]
    · exact ((projPt_eq_iff hnz hz).mpr ⟨a, ha, fun _ => rfl⟩).trans hproj

theorem projAlg_compact {X : Set (HSpace n)} (h : ProjAlg n X) : IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  rw [← unit_image S hom describes]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right (closed_zeroLocus S)).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  exact (W863SmoothChartLift.contDiffAt_projPt nz 1).continuousAt.continuousWithinAt

theorem smoothProj_compact {d : ℕ} {X : Set (HSpace n)} (h : SmoothProj n d X) : IsCompact X :=
  projAlg_compact h.1

theorem projAlg_closed {X : Set (HSpace n)} (h : ProjAlg n X) : IsClosed X :=
  (projAlg_compact h).isClosed

end W863ProjectiveCompact

-- W863CoordinateCauchy
/- A single Cauchy circle computes all coordinate derivatives at all nearby
centers. The integrals take values in a complete complex normed space. -/

namespace W863CoordinateCauchy

open Set Metric Complex
open scoped Real

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem line_derivative (y v : A) (t : ℂ) :
    HasDerivAt (fun w : ℂ => y + w • v) v t := by
  have linear : HasDerivAt (fun w : ℂ => w • v) v t := by
    have asFun : (⇑(ContinuousLinearMap.toSpanSingleton ℂ v) : ℂ → A) =
        (fun w : ℂ => w • v) := by
      funext w
      exact ContinuousLinearMap.toSpanSingleton_apply ℂ v w
    have deriv : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℂ v) v t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasDerivAt (x := t)
    rw [asFun] at deriv
    exact deriv
  exact linear.const_add y

/-- One-variable Cauchy applied to a complex line in an open domain. -/
theorem directional {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
      (2 * π * I) • fderiv ℂ f y v := by
  have hy : y ∈ U := by simpa using inside 0 (mem_closedBall_self hR.le)
  have slice : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v)) (closedBall 0 R) :=
    hf.comp (fun t _ => (line_derivative y v t).differentiableAt.differentiableWithinAt) inside
  have hfy : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (hf.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have derivative : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 :=
    hfy.comp_hasDerivAt 0 (line_derivative y v 0)
  simpa only [sub_zero, derivative.deriv] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral hR slice)

/-- The same radius works uniformly over all nearby centers and all vectors
in the closed unit ball, in any complex normed source. -/
theorem uniform_ball {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ v : A, ‖v‖ ≤ 1 →
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
        (2 * π * I) • fderiv ℂ f y v := by
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨b/2, half_pos hb, ?_⟩
  intro y hy v hv
  have inside (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (b/2)) : y + t • v ∈ U := by
    have ht' : ‖t‖ ≤ b/2 := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hy' : ‖y-x‖ < b/2 := by simpa only [mem_ball, dist_eq_norm] using hy
    have htv : ‖t • v‖ ≤ b/2 := calc
      ‖t • v‖ ≤ ‖t‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ b/2 := by rwa [mul_one]
    apply hball
    rw [mem_ball, dist_eq_norm, show y + t • v - x = (y-x) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨inside, directional ho hf y v (half_pos hb) inside⟩

/-- In a finite product the coordinate vectors have norm one for the actual
Pi supremum norm. Both the center and index may vary with a single radius. -/
theorem coordinates {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) {x : Fin d → ℂ} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ i : Fin d,
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • Pi.single i (1 : ℂ) ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • Pi.single i (1 : ℂ))) =
        (2 * π * I) • fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  obtain ⟨R, hR, h⟩ := uniform_ball ho hf hx
  exact ⟨R, hR, fun y hy i => h y hy _ (by simp [Pi.norm_single])⟩

/-- Normalization used when differentiating the circle expression in the
center. The circle never passes through zero. -/
theorem normalized {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    fderiv ℂ f y v = (2 * π * I)⁻¹ •
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) := by
  rw [directional ho hf y v hR inside, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end W863CoordinateCauchy

-- W863HolomorphicC1
/- Local continuity of the first complex derivatives without a prior C¹
hypothesis. On a fixed circle the angular integrand is jointly continuous in
the center and the angle. The fixed-interval parameter integral is continuous. -/

namespace W863HolomorphicC1

open Set Metric Complex MeasureTheory
open scoped Real ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity under the angular integral for the actual Cauchy kernel. -/
theorem continuous_circle {U B : Set A} {f : A → F} (hf : ContinuousOn f U)
    (v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ B, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    ContinuousOn (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) B := by
  let z : B × ℝ → ℂ := fun p => circleMap 0 R p.2
  let S : B × ℝ → A := fun p => p.1.val + z p • v
  have cz : Continuous z := (continuous_circleMap 0 R).comp continuous_snd
  have cs : Continuous S := (continuous_subtype_val.comp continuous_fst).add
    (cz.smul continuous_const)
  have image (p : B × ℝ) : S p ∈ U := inside p.1 p.1.property _
    (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le p.2))
  have cf : Continuous (fun p : B × ℝ => f (S p)) := hf.comp_continuous cs image
  have cn (p : B × ℝ) : z p ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous (fun p : B × ℝ => (1 : ℂ) / (z p)^2) :=
    continuous_const.div (cz.pow 2) (fun p => pow_ne_zero _ (cn p))
  let I₀ := fun (y : B) (t : ℝ) =>
    (z (y,t) * I) • (((1 : ℂ) / (z (y,t))^2) • f (S (y,t)))
  have ci : Continuous I₀.uncurry :=
    (cz.mul continuous_const).smul (ck.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : B => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t • ((1 / (circleMap 0 R t)^2) • f (y.val + circleMap 0 R t • v)))
  simp only [deriv_circleMap]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ci 0 (2*π)

/-- Each fixed direction of norm at most one has a continuous directional
derivative on the entire open domain. -/
theorem continuousAt_direction {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) (v : A) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.uniform_ball ho hf hx
  have disks (y : A) (hy : y ∈ ball x R) := (h y hy v hv).1
  have circ := continuous_circle hf.continuousOn v hR disks
  have hcont : ContinuousOn (fun y => fderiv ℂ f y v) (ball x R) :=
    (continuousOn_const.smul circ).congr fun y hy =>
      W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)
  exact hcont.continuousAt (ball_mem_nhds _ hR)

omit [CompleteSpace F] in
/-- Expand an arbitrary direction in the standard basis of the finite product. -/
theorem expand {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] F) (v : Fin d → ℂ) :
    T v = ∑ i, v i • T (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : ℂ)) := congrArg T hv
    _ = _ := by simp

theorem continuousOn_direction {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    ContinuousOn (fun y => fderiv ℂ f y v) U := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc (i : Fin d) : ContinuousAt (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    continuousAt_direction ho hf hx _ (by simp [Pi.norm_single])
  have sum : ContinuousAt (fun y => ∑ i : Fin d, v i • fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.smul (hc i)
  exact sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => expand (fderiv ℂ f y) v)

/-- Complex differentiability on the open domain implies C¹ in arbitrary finite
complex dimension. No smoothness of the derivative was assumed. -/
theorem contDiffOn_one {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  change ContDiffOn ℂ ((0 : ℕ∞ω) + 1) f U
  apply contDiffOn_succ_of_fderiv_apply hf (by simp)
  intro v
  rw [contDiffOn_zero]
  exact (continuousOn_direction ho hf v).congr fun x hx => by
    rw [fderivWithin_of_isOpen ho hx]

end W863HolomorphicC1

-- W863HolomorphicDerivative
/- Holomorphicity of the first coordinate derivative. Differentiate one fixed
Cauchy circle with respect to its complex center. A compact product of a
smaller closed center ball and the closed angular interval bounds all of
the operator-valued derivatives by one integrable constant. -/

namespace W863HolomorphicDerivative

open Set Metric Complex MeasureTheory Filter
open scoped Real Interval ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [ProperSpace A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem differentiableAt_circle {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (hD : ContinuousOn (fderiv ℂ f) U)
    (x v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ ball x R, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    DifferentiableAt ℂ (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) x := by
  let z := circleMap 0 R
  let k : ℝ → ℂ := fun t => (z t * I) * (1 / (z t)^2)
  let F₀ : A → ℝ → F := fun y t => k t • f (y + z t • v)
  let F₁ : A → ℝ → A →L[ℂ] F := fun y t => k t • fderiv ℂ f (y + z t • v)
  have cz : Continuous z := continuous_circleMap 0 R
  have nz (t : ℝ) : z t ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous k := (cz.mul continuous_const).mul
    (continuous_const.div (cz.pow 2) (fun t => pow_ne_zero _ (nz t)))
  have inz (y : A) (hy : y ∈ ball x R) (t : ℝ) : y + z t • v ∈ U :=
    inside y hy _ (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le t))
  have c₀ (y : A) (hy : y ∈ ball x R) : Continuous (F₀ y) :=
    ck.smul (hf.continuousOn.comp_continuous
      (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  have c₁ (y : A) (hy : y ∈ ball x R) : Continuous (F₁ y) :=
    ck.smul (hD.comp_continuous (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  let K : Set (A × ℝ) := closedBall x (R/2) ×ˢ uIcc 0 (2*π)
  have compact : IsCompact K := (isCompact_closedBall x (R/2)).prod isCompact_uIcc
  have image : MapsTo (fun p : A × ℝ => p.1 + z p.2 • v) K U := by
    intro p hp
    exact inz p.1 ((mem_closedBall.mp hp.1).trans_lt (half_lt_self hR)) p.2
  have cprod : ContinuousOn (fun p : A × ℝ => F₁ p.1 p.2) K :=
    (ck.comp continuous_snd).continuousOn.smul (hD.comp
      (continuous_fst.add ((cz.comp continuous_snd).smul continuous_const)).continuousOn image)
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn cprod
  have deriv_center (y : A) (hy : y ∈ ball x R) (t : ℝ) :
      HasFDerivAt (fun w => F₀ w t) (F₁ y t) y := by
    have trans : HasFDerivAt (fun w : A => w + z t • v) (ContinuousLinearMap.id ℂ A) y :=
      (hasFDerivAt_id y).add_const _
    have df := (hf.differentiableAt (ho.mem_nhds (inz y hy t))).hasFDerivAt
    simpa [F₀, F₁, Function.comp_def, Pi.smul_def] using (df.comp y trans).const_smul (k t)
  have smaller : ball x (R/2) ⊆ ball x R :=
    ball_subset_ball (half_le_self hR.le)
  have H : HasFDerivAt (fun y => ∫ t : ℝ in 0..2*π, F₀ y t)
      (∫ t : ℝ in 0..2*π, F₁ x t) x := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F₀) (F' := F₁) (μ := volume) (bound := fun _ => M) (ball_mem_nhds x (half_pos hR))
    · filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
      exact (c₀ y (smaller hy)).aestronglyMeasurable
    · exact (c₀ x (mem_ball_self hR)).intervalIntegrable _ _
    · exact (c₁ x (mem_ball_self hR)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ht y hy =>
        hM (y,t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ y hy => deriv_center y (smaller hy) t
  change DifferentiableAt ℂ (fun y => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t •
      ((1 / (circleMap 0 R t)^2) • f (y + circleMap 0 R t • v))) x
  simp only [deriv_circleMap, smul_smul]
  exact H.differentiableAt

/-- The class of holomorphic maps on any open finite complex product is closed
under taking a first coordinate derivative. -/
theorem coordinate {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (i : Fin d) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) U := by
  have hD := (W863HolomorphicC1.contDiffOn_one ho hf).continuousOn_fderiv_of_isOpen ho le_rfl
  intro x hx
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.coordinates ho hf hx
  let v : Fin d → ℂ := Pi.single i 1
  have disks (y : Fin d → ℂ) (hy : y ∈ ball x R) := (h y hy i).1
  have dc := differentiableAt_circle ho hf hD x v hR disks
  have H := dc.const_smul ((2 * π * I)⁻¹)
  apply DifferentiableAt.differentiableWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)

end W863HolomorphicDerivative

-- W863HolomorphicCharts
/- All finite regularities for holomorphic maps on finite products of complex
lines. The only analytic induction step is closedness under a first coordinate
derivative. In particular the actual registered chart parametrizations are
smooth as real maps in every complex dimension. -/

namespace W863HolomorphicCharts

open OMA.S_wp_hodge_conjecture Set Filter
open scoped ContDiff Topology BigOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem finite_order {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (r : ℕ) :
    ContDiffOn ℂ r f U := by
  induction r generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ r ih =>
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply hf (by simp)
    intro v
    have each (i : Fin d) :
        ContDiffOn ℂ r (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ih (f := fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (W863HolomorphicDerivative.coordinate ho hf i)
    have total : ContDiffOn ℂ r
        (fun x => ∑ i : Fin d, v i • fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ContDiffOn.sum fun i _ => contDiffOn_const.smul (each i)
    exact total.congr fun x hx => by
      rw [fderivWithin_of_isOpen ho hx]
      exact W863HolomorphicC1.expand (fderiv ℂ f x) v

theorem complex_smooth {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun r => finite_order ho hf r

/-- Every registered holomorphic chart, including its real-projector
normalization, is smooth on its full open chart domain. -/
theorem projected {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z) :
    ContDiffOn ℝ ∞ (fun p => projPt (z p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply W863SmoothChartLift.projected_chart hl hp
  exact (((complex_smooth hl.1 hl.2.1).restrict_scalars ℝ) p hp).contDiffAt (hl.1.mem_nhds hp)

/-- A smooth ambient map with a continuous local lift to a registered
immersed chart automatically has smooth chart coordinates. -/
theorem lifted {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {G : A → HSpace n} {v : A → HChartSpace d} {x : A} (hp : v x ∈ U)
    (hG : ContDiffAt ℝ ∞ G x) (hv : ContinuousAt v x)
    (he : (fun p => projPt (z p)) ∘ v =ᶠ[𝓝 x] G)
    (inj : Function.Injective (fderiv ℝ (fun p => projPt (z p)) (v x))) :
    ContDiffAt ℝ ∞ v x :=
  W863SmoothChartLift.contDiffAt_lift_of_injective (by simp)
    ((projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)) hG hv he inj

end W863HolomorphicCharts

-- W863ProjectiveAtlas
/- The actual underlying real smooth atlas on a registered smooth projective
set. It uses the subtype topology on X. The projectors and changes of chart
are real smooth; the model space has real dimension twice the chart dimension. -/

namespace W863ProjectiveAtlas

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Manifold ContDiff

/-- Raw charts in the exact registered direction, together with a base point
that only totalizes the inverse outside the open parameter domain. -/
structure Data {n : ℕ} (d : ℕ) (X : Set (HSpace n)) where
  base : X
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  z : HChartSpace d → Fin (n+1) → ℂ
  coord : HSpace n → HChartSpace d
  lift : HolLiftInto X U z
  openV : IsOpen V
  base_mem : base.val ∈ V
  image : (fun t => projPt (z t)) '' U = X ∩ V
  continuousCoord : ContinuousOn coord (X ∩ V)
  left : ∀ p ∈ U, coord (projPt (z p)) = p
  injective : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (z t)) p)

variable {n d : ℕ} {X : Set (HSpace n)}

namespace Data

noncomputable def geom (c : Data d X) : HChartSpace d → HSpace n := fun t => projPt (c.z t)

theorem section_on (c : Data d X) {x : HSpace n} (hx : x ∈ X ∩ c.V) :
    c.coord x ∈ c.U ∧ c.geom (c.coord x) = x := by
  rw [← c.image] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  rw [c.left p hp]
  exact ⟨hp,rfl⟩

theorem geom_mem (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    c.geom p ∈ X ∩ c.V := by
  rw [← c.image]
  exact ⟨p,hp,rfl⟩

noncomputable def param (c : Data d X) (p : HChartSpace d) : X := by
  classical
  exact if h : p ∈ c.U then ⟨c.geom p, (c.geom_mem h).1⟩ else c.base

theorem param_val (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    (c.param p).val = c.geom p := by
  classical
  simp [param, hp]

theorem continuous_param (c : Data d X) : ContinuousOn c.param c.U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have cf : Continuous (fun p : c.U => c.geom p.val) :=
    (W863HolomorphicCharts.projected c.lift).continuousOn.domRestrict
  have ce : c.U.domRestrict c.param = fun p : c.U => (⟨c.geom p.val, (c.geom_mem p.property).1⟩ : X) := by
    funext p
    exact Subtype.ext (c.param_val p.property)
  rw [ce]
  exact cf.subtype_mk _

noncomputable def chart (c : Data d X) : OpenPartialHomeomorph X (HChartSpace d) where
  toFun := fun x => c.coord x.val
  invFun := c.param
  source := Subtype.val ⁻¹' c.V
  target := c.U
  map_source' := fun {x} hx => (c.section_on ⟨x.property,hx⟩).1
  map_target' := fun {p} hp => by
    change (c.param p).val ∈ c.V
    rw [c.param_val hp]
    exact (c.geom_mem hp).2
  left_inv' := fun {x} hx => by
    obtain ⟨hp,he⟩ := c.section_on ⟨x.property,hx⟩
    exact Subtype.ext ((c.param_val hp).trans he)
  right_inv' := fun {p} hp => by
    rw [c.param_val hp]
    exact c.left p hp
  open_source := c.openV.preimage continuous_subtype_val
  open_target := c.lift.1
  continuousOn_toFun := c.continuousCoord.comp continuous_subtype_val.continuousOn
    (by intro x hx; exact ⟨x.property,hx⟩)
  continuousOn_invFun := c.continuous_param

/-- The registered continuous chart inverses have real smooth transition maps. -/
theorem transition (c b : Data d X) :
    ContDiffOn ℝ ∞ (c.chart.symm.trans b.chart) (c.chart.symm.trans b.chart).source := by
  let e := c.chart.symm.trans b.chart
  have local_eq (t : HChartSpace d) (ht : t ∈ e.source) : b.geom (e t) = c.geom t := by
    have hdom : t ∈ c.U := ht.1
    have hV : (c.param t).val ∈ b.V := ht.2
    exact (b.section_on ⟨(c.param t).property,hV⟩).2.trans (c.param_val hdom)
  intro p hp
  have hc : p ∈ c.U := hp.1
  have hb : e p ∈ b.U := b.chart.map_source hp.2
  have hs := e.open_source.mem_nhds hp
  have germ : b.geom ∘ e =ᶠ[𝓝 p] c.geom := by
    filter_upwards [hs] with t ht
    exact local_eq t ht
  have hG := ((W863HolomorphicCharts.projected c.lift) p hc).contDiffAt (c.lift.1.mem_nhds hc)
  exact (W863HolomorphicCharts.lifted b.lift hb hG (e.continuousOn.continuousAt hs)
    germ (b.injective _ hb)).contDiffWithinAt

end Data

theorem exists_center (hX : SmoothProj n d X) (x : X) : ∃ c : Data d X, c.base = x := by
  obtain ⟨U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩ := hX.2.2 x.val x.property
  exact ⟨⟨x,U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩,rfl⟩

noncomputable def chosen (hX : SmoothProj n d X) (x : X) : Data d X :=
  Classical.choose (exists_center hX x)

theorem chosen_center (hX : SmoothProj n d X) (x : X) : (chosen hX x).base = x :=
  Classical.choose_spec (exists_center hX x)

/-- A concrete charted space on the original topology of X. -/
noncomputable abbrev charted (hX : SmoothProj n d X) : ChartedSpace (HChartSpace d) X where
  atlas := range (Data.chart (d := d) (X := X))
  chartAt x := (chosen hX x).chart
  mem_chart_source x := by
    change x.val ∈ (chosen hX x).V
    simpa only [chosen_center] using (chosen hX x).base_mem
  chart_mem_atlas x := ⟨chosen hX x,rfl⟩

/-- The chosen atlas is a real C∞ manifold modeled on the standard real
normed space underlying the d-fold product of complex lines. -/
theorem manifold (hX : SmoothProj n d X) :
    letI := charted hX
    IsManifold 𝓘(ℝ, HChartSpace d) ∞ X := by
  let := charted hX
  apply isManifold_of_contDiffOn
  intro e e' hc hb
  change e ∈ range (Data.chart (d := d) (X := X)) at hc
  change e' ∈ range (Data.chart (d := d) (X := X)) at hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨b,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, Set.range_id, inter_univ, id_eq] using c.transition b

theorem model_finrank (d : ℕ) : Module.finrank ℝ (HChartSpace d) = d * 2 := by
  change Module.finrank ℝ (Fin d → ℂ) = _
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, smul_eq_mul]

end W863ProjectiveAtlas

-- W863SimplexInterior
/- The affine coordinates used in simplexPeriod determine the original barycentric
point. Two extensions agreeing with the simplex consequently have the same germ
and the same derivative at each interior point of the affine simplex.

AscentSB, findings/hodge/Audit.lean at commit 1e79be8f4a9373432247a69fae3748a59f9046b6,
lines 176–219, previously proved barycentric existence and independence of the
integral from a smooth extension. Here the inverse in both directions and
the pointwise interior germ are exposed for use with the face maps. -/

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

-- W863LocalExtension
/- Glue local ambient smooth extensions of a vector-valued simplex to the
single globally smooth map required by the registration. Extendibility on
each neighborhood is required at boundary points as well as interior points. -/

namespace W863LocalExtension

open Set Filter
open scoped Topology Manifold ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local ambient extensions of prescribed data on a closed subset of a real
finite-dimensional vector space glue globally. The target need not be
complete or finite dimensional. No independent continuity of the data is needed. -/
theorem extend_closed {C : Set A} (closed : IsClosed C) (f : C → E)
    (loc : ∀ x : C, ∃ U ∈ 𝓝 (x : A), ∃ g : A → E,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : C, (y : A) ∈ U → g y = f y) :
    ∃ g : A → E, ContDiff ℝ ∞ g ∧ ∀ x : C, g x = f x := by
  classical
  let T (x : A) : Set E := if h : x ∈ C then {f ⟨x, h⟩} else univ
  have convex (x : A) : Convex ℝ (T x) := by
    by_cases hx : x ∈ C
    · simpa only [T, dif_pos hx] using convex_singleton (f ⟨x, hx⟩)
    · simpa only [T, dif_neg hx] using (convex_univ : Convex ℝ (univ : Set E))
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, A) (n := ⊤) convex (by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h, hd, he⟩ := loc ⟨x, hx⟩
        refine ⟨U, hU, h, hd.contMDiffOn, ?_⟩
        intro y hy
        by_cases hC : y ∈ C
        · simpa only [T, dif_pos hC, mem_singleton_iff] using he ⟨y, hC⟩ hy
        · simp only [T, dif_neg hC, mem_univ]
      · refine ⟨Cᶜ, closed.isOpen_compl.mem_nhds hx, fun _ => (0 : E), contMDiffOn_const, ?_⟩
        intro y hy
        simp only [T, dif_neg (show y ∉ C from hy), mem_univ])
  refine ⟨g, g.contMDiff.contDiff, fun x => ?_⟩
  simpa only [T, dif_pos x.property, mem_singleton_iff] using hg x.val

/-- Local criterion on the actual affine coordinates of the registered simplex,
including dimension zero and all facets. -/
theorem smoothSimplex_iff_local {j : ℕ} (s : Simplex j E) :
    IsSmoothSimplex s ↔
      ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex j, ∃ U ∈ 𝓝 x, ∃ g : Param j → E, ContDiffOn ℝ ∞ g U ∧
        ∀ t : BarySimplex j, affine t ∈ U → g (affine t) = s t := by
  constructor
  · rintro ⟨g, hg, he⟩ _ _
    exact ⟨univ, Filter.univ_mem, g, (contDiff_infty.mpr hg).contDiffOn, fun t _ => he t⟩
  · intro h
    let f : OMA.S_wp_hodge_conjecture.stdSimplex j → E := fun x => s (bary x.val x.property)
    obtain ⟨g, hg, he⟩ := extend_closed (W863SimplexSlice.closed_domain j) f (by
      intro x
      obtain ⟨U, hU, g, hd, agree⟩ := h x.val x.property
      refine ⟨U, hU, g, hd, ?_⟩
      intro y hy
      have ht : affine (bary y.val y.property) ∈ U := by
        simpa only [affine_bary] using hy
      simpa only [f, affine_bary] using agree (bary y.val y.property) ht)
    refine ⟨g, contDiff_infty.mp hg, fun t => ?_⟩
    simpa only [f, bary_affine] using he ⟨affine t, affine_mem t⟩

/-- Postcomposition only needs to be smooth on an ambient open neighborhood of
the simplex image. The target simplex is given explicitly, so no global
continuity or smoothness of the postcomposing function is implicit. -/
theorem smooth_of_comp_on_neighborhood {j : ℕ} (s : Simplex j E) (t : Simplex j F)
    (hs : IsSmoothSimplex s) (h : E → F) {V : Set E}
    (ho : IsOpen V) (hd : ContDiffOn ℝ ∞ h V) (inside : ∀ a, s a ∈ V)
    (agree : ∀ a, t a = h (s a)) : IsSmoothSimplex t := by
  obtain ⟨g, hg, he⟩ := hs
  have hg' : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  apply (smoothSimplex_iff_local t).mpr
  intro x hx
  have gx : g x ∈ V := by
    have eqn := he (bary x hx)
    change g (affine (bary x hx)) = _ at eqn
    rw [affine_bary] at eqn
    rw [eqn]
    exact inside _
  let U := g ⁻¹' V
  refine ⟨U, (ho.preimage hg'.continuous).mem_nhds gx, h ∘ g, hd.comp hg'.contDiffOn
    (fun _ hy => hy), ?_⟩
  intro a _
  exact (congrArg h (he a)).trans (agree a).symm

end W863LocalExtension

-- W863ChartInverse
/- An inverse of an embedded smooth chart has a smooth ambient extension near
each point of its image. In particular, changing to chart coordinates preserves
the registration's global-extension notion of a smooth simplex, even on corners. -/

namespace W863ChartInverse

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local inverse to an immersion, defined and smooth on an actual ambient
neighborhood. The C¹ inverse is C¹ throughout a neighborhood; there its
differential gives a left inverse pointwise, upgrading it to C∞ at every
point. Thus the smooth neighborhood does not shrink with the derivative order. -/
theorem ambient_left_inverse {U : Set P} {f : P → E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧
      ∀ᶠ a in 𝓝 p, H (f a) = a := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  let q : P → P := fun a => L (f a)
  have hq : ContDiffOn ℝ ∞ q U := L.contDiff.comp_contDiffOn hf
  have hf₁ := ((contDiffOn_infty.mp hf) 1).contDiffAt (ho.mem_nhds hp)
  have hq₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hp)
  have hid : L.comp (fderiv ℝ f p) = (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) p := by
    rw [← hid]
    exact L.hasFDerivAt.comp p (hf₁.differentiableAt one_ne_zero).hasFDerivAt
  let e := hq₁.toOpenPartialHomeomorph q dq one_ne_zero
  have ps : p ∈ e.source := hq₁.mem_toOpenPartialHomeomorph_source dq one_ne_zero
  have pt : q p ∈ e.target := hq₁.image_mem_toOpenPartialHomeomorph_target dq one_ne_zero
  have inv₁ : ContDiffAt ℝ 1 (e.symm : P → P) (q p) := hq₁.to_localInverse dq one_ne_zero
  have intoU : ∀ᶠ y in 𝓝 (q p), e.symm y ∈ U := by
    apply e.continuousAt_symm pt
    have hbase : e.symm (q p) = p := e.left_inv ps
    rw [hbase]
    exact ho.mem_nhds hp
  have smooth : ∀ᶠ y in 𝓝 (q p), ContDiffAt ℝ ∞ (e.symm : P → P) y := by
    filter_upwards [e.open_target.mem_nhds pt, intoU, inv₁.eventually (by norm_num)] with y hy hU h₁
    have back : q (e.symm y) = y := e.right_inv hy
    have hqa := hq.contDiffAt (ho.mem_nhds hU)
    have hqa₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hU)
    have invD : HasFDerivAt (e.symm : P → P) (fderiv ℝ (e.symm : P → P) y) (q (e.symm y)) := by
      rw [back]
      exact (h₁.differentiableAt one_ne_zero).hasFDerivAt
    have leftGerm : (e.symm : P → P) ∘ q =ᶠ[𝓝 (e.symm y)] id := e.eventually_left_inverse' hy
    have compD := invD.comp (e.symm y) (hqa₁.differentiableAt one_ne_zero).hasFDerivAt
    have eqD := (compD.congr_of_eventuallyEq leftGerm.symm).fderiv
    rw [fderiv_id] at eqD
    have invL : Function.LeftInverse (fderiv ℝ (e.symm : P → P) y) (fderiv ℝ q (e.symm y)) :=
      fun a => congrArg (fun T : P →L[ℝ] P => T a) eqD.symm
    exact W863SmoothChartLift.contDiffAt_lift_all hqa contDiffAt_id
      (h₁.of_le (by norm_num)) (e.eventually_right_inverse hy) _ invL
  let H : E → P := (e.symm : P → P) ∘ L
  have pulled : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ (e.symm : P → P) (L x) :=
    L.continuous.continuousAt smooth
  have good : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ H x :=
    pulled.mono fun x hx => hx.comp x L.contDiff.contDiffAt
  exact ⟨H, {x | ContDiffAt ℝ ∞ H x}, good, fun x hx => (show ContDiffAt ℝ ∞ H x from hx).contDiffWithinAt,
    e.eventually_left_inverse ps⟩

/-- The ambient extension agrees with the given continuous chart inverse on a
relative neighborhood in the chart image. -/
theorem relative_inverse {U : Set P} {f : P → E} {h : E → P} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) (hh : ContinuousOn h (f '' U))
    (left : ∀ a ∈ U, h (f a) = a) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧ H =ᶠ[𝓝[f '' U] (f p)] h := by
  obtain ⟨H, O, hO, hd, hloc⟩ := ambient_left_inverse ho hf hp inj
  refine ⟨H, O, hO, hd, ?_⟩
  have hm : f p ∈ f '' U := ⟨p, hp, rfl⟩
  have atH : ∀ᶠ a in 𝓝 (h (f p)), H (f a) = a := by rwa [left p hp]
  filter_upwards [(hh (f p) hm).tendsto atH, self_mem_nhdsWithin] with y hy hY
  obtain ⟨a, ha, rfl⟩ := hY
  change H (f (h (f a))) = h (f a) at hy
  simpa only [left a ha] using hy

/-- Passing a supported smooth simplex through chart coordinates preserves the
registered smoothness predicate, including across the simplex boundary. -/
theorem smooth_inverse_simplex {U : Set P} {f : P → E} {h : E → P}
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (inj : ∀ p ∈ U, Function.Injective (fderiv ℝ f p))
    (hh : ContinuousOn h (f '' U)) (left : ∀ p ∈ U, h (f p) = p)
    {j : ℕ} (s : Simplex j E) (t : Simplex j P) (hs : IsSmoothSimplex s)
    (inside : ∀ a, s a ∈ f '' U) (agree : ∀ a, t a = h (s a)) : IsSmoothSimplex t := by
  obtain ⟨g, hg, he⟩ := hs
  have hg' : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  apply (W863LocalExtension.smoothSimplex_iff_local t).mpr
  intro x hx
  have gx : g x ∈ f '' U := by
    have eqn := he (bary x hx)
    change g (affine (bary x hx)) = _ at eqn
    rw [affine_bary] at eqn
    rw [eqn]
    exact inside _
  obtain ⟨p, hp, heq⟩ := gx
  obtain ⟨H, O, hO, hd, hloc⟩ := relative_inverse ho hf hp (inj p hp) hh left
  rw [heq] at hO hloc
  let S := {y : E | y ∈ f '' U → H y = h y}
  have hS : S ∈ 𝓝 (g x) := eventually_nhdsWithin_iff.mp hloc
  let V := g ⁻¹' (O ∩ S)
  have hV : V ∈ 𝓝 x := hg'.continuous.continuousAt (inter_mem hO hS)
  refine ⟨V, hV, H ∘ g, hd.comp hg'.contDiffOn (fun _ hy => hy.1), ?_⟩
  intro a ha
  have hI : g (affine a) ∈ f '' U := by
    rw [show g (affine a) = s a from he a]
    exact inside a
  exact (ha.2 hI).trans ((congrArg h (he a)).trans (agree a).symm)

end W863ChartInverse

-- W863ProjectiveRetraction
/- A smooth ambient map retracting a whole neighborhood of each registered
smooth projective set. The retraction is produced from the registered charts. -/
namespace W863ProjectiveRetraction

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture

variable {n d : ℕ} {X : Set (HSpace n)}

/-- Local chart coordinates extend off X near the chart center. After shrinking,
postcomposing them with the chart gives a local ambient retraction. -/
theorem chart_retraction (c : W863ProjectiveAtlas.Data d X) :
    ∃ V : Set (HSpace n), IsOpen V ∧ c.base.val ∈ V ∧ ∃ r : HSpace n → HSpace n,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y := by
  let x := c.base.val
  have hx : x ∈ X ∩ c.V := ⟨c.base.property,c.base_mem⟩
  obtain ⟨hp,hbase⟩ := c.section_on hx
  have image : c.geom '' c.U = X ∩ c.V := c.image
  have sm : ContDiffOn ℝ ∞ c.geom c.U := W863HolomorphicCharts.projected c.lift
  have cc : ContinuousOn c.coord (c.geom '' c.U) := by
    rw [image]
    exact c.continuousCoord
  obtain ⟨H,O,hO,hd,eqn⟩ := W863ChartInverse.relative_inverse
    c.lift.1 sm hp (c.injective _ hp) cc c.left
  rw [hbase] at hO eqn
  have hximg : x ∈ c.geom '' c.U := by
    rw [image]
    exact hx
  have agrees : ∀ᶠ y in 𝓝 x, y ∈ c.geom '' c.U → H y = c.coord y :=
    eventually_nhdsWithin_iff.mp eqn
  have hcenter : H x = c.coord x := agrees.self_of_nhds hximg
  have intoU : ∀ᶠ y in 𝓝 x, H y ∈ c.U := by
    apply (hd.contDiffAt hO).continuousAt
    rw [hcenter]
    exact c.lift.1.mem_nhds hp
  let S := {y : HSpace n | y ∈ O ∧ H y ∈ c.U ∧ y ∈ c.V ∧
    (y ∈ c.geom '' c.U → H y = c.coord y)}
  have hs : S ∈ 𝓝 x := by
    filter_upwards [hO, intoU, c.openV.mem_nhds hx.2, agrees] with y hy hU hV he
    exact ⟨hy,hU,hV,he⟩
  obtain ⟨V,sub,ho,hpV⟩ := mem_nhds_iff.mp hs
  refine ⟨V,ho,hpV,c.geom ∘ H,sm.comp (hd.mono (fun y hy => (sub hy).1))
    (fun y hy => (sub hy).2.1),fun y hy => (c.geom_mem (sub hy).2.1).1,?_⟩
  intro y hy hX
  have hXV : y ∈ X ∩ c.V := ⟨hX,(sub hy).2.2.1⟩
  have hIm : y ∈ c.geom '' c.U := by
    rw [image]
    exact hXV
  change c.geom (H y) = y
  rw [(sub hy).2.2.2 hIm]
  exact (c.section_on hXV).2

/-- The requested ambient retraction with one smooth map on all coordinates.
This works with the registered real finite-dimensional projector space. -/
theorem exists_retraction (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set (HSpace n), IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  apply W863CompactRetraction.of_local (W863ProjectiveCompact.smoothProj_compact hX)
  intro p
  obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX p
  simpa only [hc] using chart_retraction c

end W863ProjectiveRetraction

-- W863ProjectiveEuclidean
/- # The Euclidean metric on real projector coordinates

The registered matrix space has the product topology. Splitting its complex
entries gives a real continuous linear equivalence with Euclidean space. This
transports the compact projective set and its neighborhood retraction, while
the Euclidean distance uses every real and imaginary component. -/

namespace W863ProjectiveEuclidean

open OMA.S_wp_hodge_conjecture W863RealEquations Set
open scoped BigOperators ContDiff

abbrev Index (n : ℕ) := Bool × (Fin (n+1) × Fin (n+1))
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Index n)

/-- Separate the real and imaginary coordinates of each matrix entry. -/
noncomputable def e (n : ℕ) : HSpace n ≃L[ℝ] Ambient n := by
  let coords : HSpace n ≃ₗ[ℝ] Ambient n :=
    { toFun := fun M => WithLp.toLp 2 (realCoordinates M)
      invFun := fun y i => ⟨y (false, i), y (true, i)⟩
      left_inv := by
        intro M
        funext i
        exact Complex.ext rfl rfl
      right_inv := by
        intro y
        apply PiLp.ext
        rintro ⟨flag, i⟩
        cases flag <;> rfl
      map_add' := by
        intro A B
        apply PiLp.ext
        rintro ⟨flag, i⟩
        cases flag <;> rfl
      map_smul' := by
        intro r A
        apply PiLp.ext
        rintro ⟨flag, i⟩
        cases flag
        · exact Complex.reCLM.map_smul r (A i)
        · exact Complex.imCLM.map_smul r (A i) }
  exact coords.toContinuousLinearEquiv

@[simp] theorem e_apply (n : ℕ) (A : HSpace n) (i : Index n) :
    e n A i = realCoordinates A i := rfl

@[simp] theorem e_symm_apply (n : ℕ) (y : Ambient n) (i : Fin (n+1) × Fin (n+1)) :
    (e n).symm y i = (⟨y (false, i), y (true, i)⟩ : ℂ) := rfl

theorem dist_sq (n : ℕ) (A B : HSpace n) :
    dist (e n A) (e n B) ^ 2 =
      ∑ i : Index n, (realCoordinates A i - realCoordinates B i) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, e_apply, Real.dist_eq, sq_abs]

theorem compact_image {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    IsCompact (e n '' X) :=
  (W863ProjectiveCompact.smoothProj_compact hX).image (e n).continuous

/-- A globally smooth Euclidean-space map restricts to a retraction of an
open neighborhood of the projective image. -/
theorem exists_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ F : Ambient n → Ambient n, ContDiff ℝ ∞ F ∧ (∀ y ∈ e n '' X, F y = y) ∧
      ∃ V : Set (Ambient n), IsOpen V ∧ e n '' X ⊆ V ∧ MapsTo F V (e n '' X) := by
  obtain ⟨R, smooth, fixes, U, hU, sub, maps⟩ := W863ProjectiveRetraction.exists_retraction hX
  let E := e n
  refine ⟨fun y => E (R (E.symm y)), E.contDiff.comp (smooth.comp E.symm.contDiff), ?_,
    E.symm ⁻¹' U, hU.preimage E.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change E (R (E.symm (E x))) = E x
    rw [E.symm_apply_apply, fixes x hx]
  · rintro _ ⟨x, hx, rfl⟩
    change E.symm (E x) ∈ U
    simpa only [E.symm_apply_apply] using sub hx
  · intro y hy
    exact ⟨R (E.symm y), maps hy, rfl⟩

end W863ProjectiveEuclidean

-- W863MatrixEquations
/- Polynomial equations for a registered projective algebraic set in its
actual matrix coordinates. A nonzero column recovers the projector. This
gives equations on the entries and their complex conjugates without
quantifying over representatives or dividing by a matrix entry. -/
namespace W863MatrixEquations

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863PlanePresentation W863SegreCalculus
open scoped BigOperators

abbrev Index (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev AmbientPoly (n : ℕ) := MvPolynomial (Bool × Index n) ℂ

variable {n : ℕ}

noncomputable abbrev doubled (A : HSpace n) : Bool × Index n → ℂ :=
  W863RealEquations.conjugateCoordinates A

noncomputable def traceEquation (n : ℕ) : AmbientPoly n :=
  (∑ i : Fin (n+1), MvPolynomial.X (false, (i,i))) - 1

noncomputable def columnNorm (j : Fin (n+1)) : AmbientPoly n :=
  ∑ i : Fin (n+1), MvPolynomial.X (false, (i,j)) * MvPolynomial.X (true, (i,j))

noncomputable def columnIdentity (i l j : Fin (n+1)) : AmbientPoly n :=
  MvPolynomial.X (false, (i,l)) * columnNorm j -
    MvPolynomial.X (false, (i,j)) * MvPolynomial.X (true, (l,j))

noncomputable def onColumn (j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) ℂ) :
    AmbientPoly n := MvPolynomial.rename (fun i => (false, (i,j))) f

theorem eval_trace (A : HSpace n) :
    MvPolynomial.eval (doubled A) (traceEquation n) = trace A - 1 := by
  simp only [traceEquation, map_sub, map_sum, map_one, MvPolynomial.eval_X, doubled, W863RealEquations.conjugateCoordinates, trace]

theorem eval_column (A : HSpace n) (i l j : Fin (n+1)) :
    MvPolynomial.eval (doubled A) (columnIdentity i l j) =
      A (i,l) * (∑ t, A (t,j) * star (A (t,j))) - A (i,j) * star (A (l,j)) := by
  simp only [columnIdentity, columnNorm, map_sub, map_mul, map_sum, MvPolynomial.eval_X, doubled, W863RealEquations.conjugateCoordinates]

theorem eval_onColumn (A : HSpace n) (j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.eval (doubled A) (onColumn j f) = MvPolynomial.eval (column A j) f :=
  MvPolynomial.eval_rename _ _ _

private theorem projector_identity (z : Coordinates n) (hz : z ≠ 0) (i l j : Fin (n+1)) :
    MvPolynomial.eval (doubled (projPt z)) (columnIdentity i l j) = 0 := by
  let A := projPt z
  let v := column A j
  rw [eval_column, sub_eq_zero]
  change A (i,l) * (∑ t, v t * star (v t)) = v i * star (v l)
  by_cases h : v = 0
  · simp [h]
  · let a := star (z j) / (∑ t, z t * star (z t))
    have scaled : v = a • z := column_projPt z j
    have ha : a ≠ 0 := fun zero => h (scaled.trans (by rw [zero, zero_smul]))
    have e : projPt v = A := (projPt_eq_iff h hz).mpr ⟨a, ha, fun t => congrFun scaled t⟩
    have entry := congrFun e (i,l)
    change v i * star (v l) / (∑ t, v t * star (v t)) = A (i,l) at entry
    exact ((div_eq_iff (sum_mul_star_ne_zero h)).mp entry).symm

def constraints (P : Set (MvPolynomial (Fin (n+1)) ℂ)) : Set (AmbientPoly n) :=
  {q | q = traceEquation n ∨ (∃ i l j, q = columnIdentity i l j) ∨
    ∃ f ∈ P, ∃ j, q = onColumn j f}

/-- The trace forces at least one nonzero column. The identity for this
column recovers every matrix entry from its homogeneous representative. -/
theorem affine_presentation {X : Set (HSpace n)} (P : Set (MvPolynomial (Fin (n+1)) ℂ))
    (hom : ∀ f ∈ P, ∃ d : ℕ, f.IsHomogeneous d)
    (locus : ∀ x, x ∈ X ↔ ∃ z : Coordinates n, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ P, MvPolynomial.eval z f = 0) (A : HSpace n) :
    A ∈ X ↔ ∀ q ∈ constraints P, MvPolynomial.eval (doubled A) q = 0 := by
  constructor
  · intro ha
    obtain ⟨z,hz,rfl,hp⟩ := (locus A).mp ha
    rintro q (rfl | ⟨i,l,j,rfl⟩ | ⟨f,hf,j,rfl⟩)
    · rw [eval_trace, trace_projPt hz, sub_self]
    · exact projector_identity z hz i l j
    · obtain ⟨d,hd⟩ := hom f hf
      rw [eval_onColumn, column_projPt, W863SegreClosed.eval_smul hd, hp f hf, mul_zero]
  · intro zero
    have tr : trace A = 1 :=
      sub_eq_zero.mp ((eval_trace A).symm.trans (zero _ (Or.inl rfl)))
    obtain ⟨j, hj⟩ : ∃ j : Fin (n+1), column A j ≠ 0 := by
      by_contra! all
      have diag (i : Fin (n+1)) : A (i,i) = 0 := congrFun (all i) i
      have impossible : (0 : ℂ) = 1 := by simpa only [trace, diag, Finset.sum_const_zero] using tr
      exact zero_ne_one impossible
    apply (locus A).mpr
    refine ⟨column A j, hj, ?_, fun f hf =>
      (eval_onColumn A j f).symm.trans (zero _ (Or.inr (Or.inr ⟨f,hf,j,rfl⟩)))⟩
    funext ij
    change A (ij.1,j) * star (A (ij.2,j)) / (∑ t, A (t,j) * star (A (t,j))) = A ij
    apply (div_eq_iff (sum_mul_star_ne_zero hj)).mpr
    exact (sub_eq_zero.mp ((eval_column A ij.1 ij.2 j).symm.trans
      (zero _ (Or.inr (Or.inl ⟨ij.1,ij.2,j,rfl⟩))))).symm

/-- Hilbert's basis theorem removes the possible infinite family of
homogeneous input equations, after passage to ambient matrix coordinates. -/
theorem finite_equations {X : Set (HSpace n)} (alg : ProjAlg n X) :
    ∃ S : Finset (AmbientPoly n), ∀ A : HSpace n, A ∈ X ↔
      ∀ q ∈ S, MvPolynomial.eval (doubled A) q = 0 := by
  classical
  obtain ⟨P,hom,locus⟩ := alg
  let U := constraints P
  obtain ⟨S, spans⟩ := Ideal.fg_of_isNoetherianRing (Ideal.span U)
  refine ⟨S, fun A => ?_⟩
  let K := RingHom.ker (MvPolynomial.eval (doubled A))
  have eqn (T : Set (AmbientPoly n)) :
      (∀ q ∈ T, MvPolynomial.eval (doubled A) q = 0) ↔ Ideal.span T ≤ K := by
    constructor
    · intro vanishes
      apply Ideal.span_le.mpr
      intro q hq
      exact (RingHom.mem_ker (f := MvPolynomial.eval (doubled A)) (r := q)).mpr (vanishes q hq)
    · intro bounded q hq
      exact (RingHom.mem_ker (f := MvPolynomial.eval (doubled A)) (r := q)).mp
        (bounded (Ideal.subset_span hq))
  calc
    A ∈ X ↔ ∀ q ∈ U, MvPolynomial.eval (doubled A) q = 0 := affine_presentation P hom locus A
    _ ↔ Ideal.span U ≤ K := eqn U
    _ ↔ Ideal.span (S : Set (AmbientPoly n)) ≤ K := by rw [spans]
    _ ↔ ∀ q ∈ S, MvPolynomial.eval (doubled A) q = 0 := (eqn (S : Set (AmbientPoly n))).symm

/-- Every registered projective algebraic set is an affine real algebraic
set in the real and imaginary parts of its projector matrix entries. -/
theorem finite_real_equations {X : Set (HSpace n)} (alg : ProjAlg n X) :
    ∃ equations : Finset (MvPolynomial (Bool × Index n) ℝ),
      ∀ A : HSpace n, A ∈ X ↔
        ∀ f ∈ equations, MvPolynomial.eval (W863RealEquations.realCoordinates A) f = 0 := by
  classical
  obtain ⟨S, hS⟩ := finite_equations alg
  obtain ⟨Q, hQ⟩ := W863RealEquations.conjugate_zeros (fun p : ↥S => p.val)
  refine ⟨Finset.univ.image Q, fun A => ?_⟩
  have complexZero : A ∈ X ↔ ∀ p : ↥S, MvPolynomial.eval (doubled A) p.val = 0 := by
    rw [hS A]
    exact ⟨fun h p => h p.val p.property, fun h p hp => h ⟨p,hp⟩⟩
  refine (complexZero.trans (hQ A)).trans ⟨?_, ?_⟩
  · intro h f hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
    exact h p
  · intro h p
    exact h _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)

end W863MatrixEquations

-- W863ProjectiveNearest
/- The graph of the nearest projector point on a tube, expressed by real
polynomial distances and the finite real equations for the projective set.
The competitor in the minimizing inequality ranges over all matrices. -/
namespace W863ProjectiveNearest

open Set Metric OMA.S_wp_hodge_conjecture W863RealEquations W863ProjectiveEuclidean
open scoped BigOperators ContDiff

variable {n d : ℕ} {X : Set (HSpace n)}

noncomputable def squaredDistance (A B : HSpace n) : ℝ :=
  ∑ i : Index n, (realCoordinates A i - realCoordinates B i)^2

theorem squaredDistance_eq (A B : HSpace n) :
    squaredDistance A B = dist (e n A) (e n B)^2 := (dist_sq n A B).symm

private theorem distance_order (A B C : HSpace n) :
    squaredDistance A B ≤ squaredDistance A C ↔ dist (e n A) (e n B) ≤ dist (e n A) (e n C) := by
  rw [squaredDistance_eq, squaredDistance_eq]
  exact sq_le_sq₀ dist_nonneg dist_nonneg

/-- One finite real polynomial system and one positive radius work for
every query. Within the tube, the minimizing formula selects just one
point, and changes of query move that point by at most twice as far. -/
theorem graph {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ equations : Finset (MvPolynomial (Index n) ℝ), ∃ δ : ℝ, 0 < δ ∧
      ∃ p : HSpace n → HSpace n,
      (∀ A, A ∈ X ↔ ∀ f ∈ equations, MvPolynomial.eval (realCoordinates A) f = 0) ∧
      (∀ A, p A ∈ X) ∧ (∀ A ∈ X, p A = A) ∧
      (∀ A, (∃ C ∈ X, squaredDistance A C < δ^2) → ∀ B, B = p A ↔
        (∀ f ∈ equations, MvPolynomial.eval (realCoordinates B) f = 0) ∧
        ∀ C, (∀ f ∈ equations, MvPolynomial.eval (realCoordinates C) f = 0) →
          squaredDistance A B ≤ squaredDistance A C) ∧
      ∀ A B, (∃ C ∈ X, squaredDistance A C < δ^2) → (∃ C ∈ X, squaredDistance B C < δ^2) →
        dist (e n (p A)) (e n (p B)) ≤ 2 * dist (e n A) (e n B) := by
  classical
  obtain ⟨equations, locus⟩ := W863MatrixEquations.finite_real_equations hX.1
  let Z := e n '' X
  have inhabited : Z.Nonempty := hX.2.1.nonempty.image _
  obtain ⟨r, hr, fixed, U, hu, inside, maps⟩ := W863ProjectiveEuclidean.exists_retraction hX
  obtain ⟨δ, pos, p, closest, fixes, unique, lip⟩ := W863NearestPoints.tube_projection
    (compact_image hX) inhabited (hr.of_le (by decide)) fixed hu inside maps
  let P : HSpace n → HSpace n := fun A => (e n).symm (p (e n A))
  have projected (A : HSpace n) : e n (P A) = p (e n A) := (e n).apply_symm_apply _
  have member (B : HSpace n) : e n B ∈ Z ↔ B ∈ X := by
    constructor
    · rintro ⟨C,hC,equal⟩
      exact (e n).injective equal ▸ hC
    · exact fun h => ⟨B,h,rfl⟩
  have near (A : HSpace n) (h : ∃ C ∈ X, squaredDistance A C < δ^2) :
      infDist (e n A) Z < δ := by
    obtain ⟨C,hC,bound⟩ := h
    rw [squaredDistance_eq] at bound
    exact (infDist_le_dist_of_mem ((member C).mpr hC)).trans_lt
      ((sq_lt_sq₀ dist_nonneg pos.le).mp bound)
  refine ⟨equations,δ,pos,P,locus,?_,?_,?_,?_⟩
  · intro A
    apply (member _).mp
    rw [projected]
    exact (closest _).1
  · intro A ha
    apply (e n).injective
    rw [projected, fixes _ ((member A).mpr ha)]
  · intro A ha B
    have eqn : e n B = p (e n A) ↔ B = P A := by
      rw [← projected A]
      exact (e n).injective.eq_iff
    rw [← eqn, ← unique (e n A) (near A ha) (e n B)]
    constructor
    · intro h
      exact ⟨(locus B).mp ((member B).mp h.1), fun C hC =>
        (distance_order A B C).mpr (h.2 _ ((member C).mpr ((locus C).mpr hC)))⟩
    · rintro ⟨hB,minimum⟩
      refine ⟨(member B).mpr ((locus B).mpr hB), ?_⟩
      rintro _ ⟨C,hC,rfl⟩
      exact (distance_order A B C).mp (minimum C ((locus C).mp hC))
  · intro A B ha hb
    rw [projected, projected]
    exact lip _ _ (near A ha) (near B hb)

end W863ProjectiveNearest

-- W863TubeExtension
/- A point selection that is continuous on an open distance tube has a
globally continuous extension agreeing with it on a smaller closed tube.
This uses only the inward collar and the vector-space structure of the target. -/

namespace W863TubeExtension

open scoped Topology
open Filter

/-- At distances at most `δ/3`, the extension agrees exactly with `p`. -/
theorem extend {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set E) {δ : ℝ} (hδ : 0 < δ) (p : E → F)
    (hp : ContinuousOn p {x | Metric.infDist x X < δ}) :
    ∃ R : C(E, F), ∀ x, Metric.infDist x X ≤ δ / 3 → R x = p x := by
  let d := fun x : E => Metric.infDist x X
  have hd : Continuous d := Metric.continuous_infDist_pt X
  have third : 0 < δ / 3 := by linarith
  let weight := fun x : E => min 1 (max 0 ((2 * δ / 3 - d x) / (δ / 3)))
  have hw : Continuous weight :=
    continuous_const.min (continuous_const.max ((continuous_const.sub hd).div_const _))
  have inside : IsOpen {z : E | d z < δ} := isOpen_lt hd continuous_const
  have outside : IsOpen {z : E | 2 * δ / 3 < d z} := isOpen_lt continuous_const hd
  refine ⟨⟨fun x => weight x • p x, continuous_iff_continuousAt.mpr ?_⟩, ?_⟩
  · intro x
    by_cases hx : d x < δ
    · exact hw.continuousAt.smul ((hp x hx).continuousAt (inside.mem_nhds hx))
    · have far : δ ≤ d x := le_of_not_gt hx
      have near : ∀ᶠ z in 𝓝 x, 2 * δ / 3 < d z :=
        outside.mem_nhds (show 2 * δ / 3 < d x by linarith)
      apply (continuousAt_const : ContinuousAt (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
      refine near.mono fun z hz => ?_
      have nonpos : (2 * δ / 3 - d z) / (δ / 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) third.le
      simp only [weight, max_eq_left nonpos, min_eq_right zero_le_one, zero_smul]
  · intro x hx
    have close : d x ≤ δ / 3 := hx
    have unit : 1 ≤ (2 * δ / 3 - d x) / (δ / 3) :=
      (le_div_iff₀ third).mpr (by linarith)
    change weight x • p x = p x
    simp only [weight, max_eq_right (zero_le_one.trans unit), min_eq_left unit, one_smul]

end W863TubeExtension

-- W863ClosestTube
/- A single continuous map on the registered matrix space gives the unique
nearest projector near the variety. The tube uses the registered distance.
The minimizing formula uses the squared Euclidean distance on real matrix
coordinates and the same polynomial equations for every query. -/

namespace W863ClosestTube

open OMA.S_wp_hodge_conjecture W863ProjectiveEuclidean W863ProjectiveNearest
open W863RealEquations Metric

/-- The common real zero set in the actual matrix coordinates. -/
def equationLocus {n : ℕ} (P : Finset (MvPolynomial (Index n) ℝ)) : Set (HSpace n) :=
  {A | ∀ f ∈ P, MvPolynomial.eval (realCoordinates A) f = 0}

theorem exists_retraction_controlled {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ R : C(HSpace n, HSpace n), ∃ δ : ℝ,
      0 < δ ∧ X = equationLocus P ∧ (∀ x ∈ X, R x = x) ∧
      (∀ x ∈ X, ∀ y, dist y x < δ → R y ∈ X ∧
        ∀ B, B = R y ↔ B ∈ equationLocus P ∧
          ∀ C ∈ equationLocus P, squaredDistance y B ≤ squaredDistance y C) ∧
      ∀ A B, (∃ x ∈ X, dist A x < δ) → (∃ x ∈ X, dist B x < δ) →
        dist (e n (R A)) (e n (R B)) ≤ 2 * dist (e n A) (e n B) := by
  obtain ⟨P, t, ht, p, locus, member, fixed, minimum, lip⟩ := W863ProjectiveNearest.graph hX
  have forward : UniformContinuous (fun A : HSpace n => e n A) :=
    (e n).toContinuousLinearMap.uniformContinuous
  have inverse : UniformContinuous (fun z : Ambient n => (e n).symm z) :=
    (e n).symm.toContinuousLinearMap.uniformContinuous
  obtain ⟨r, hr, control⟩ := Metric.uniformContinuous_iff.mp forward t ht
  have eligible (A : HSpace n) (ha : infDist A X < r) :
      ∃ C ∈ X, squaredDistance A C < t ^ 2 := by
    obtain ⟨C, hC, close⟩ := (infDist_lt_iff hX.2.1.nonempty).mp ha
    exact ⟨C, hC, (squaredDistance_eq A C).trans_lt
      ((sq_lt_sq₀ dist_nonneg ht.le).mpr (control close))⟩
  have continuous : ContinuousOn p {A | infDist A X < r} := by
    apply Metric.continuousOn_iff.mpr
    intro A hA ε hε
    obtain ⟨a, ha, back⟩ := Metric.uniformContinuous_iff.mp inverse ε hε
    obtain ⟨b, hb, front⟩ := Metric.uniformContinuous_iff.mp forward (a / 2) (half_pos ha)
    refine ⟨b, hb, ?_⟩
    intro B hB close
    have step : 2 * dist (e n B) (e n A) < a := by linarith [front close]
    have near := (lip B A (eligible B hB) (eligible A hA)).trans_lt step
    simpa only [(e n).symm_apply_apply] using back near
  obtain ⟨R, agree⟩ := W863TubeExtension.extend X hr p continuous
  have third : 0 < r / 3 := by linarith
  refine ⟨P, R, r / 3, third, ?_, ?_, ?_, ?_⟩
  · ext A
    exact locus A
  · intro x hx
    have close : infDist x X ≤ r / 3 := by
      rw [infDist_zero_of_mem hx]
      exact third.le
    exact (agree x close).trans (fixed x hx)
  · intro x hx y close
    have short : infDist y X < r / 3 := (infDist_le_dist_of_mem hx).trans_lt close
    have near : infDist y X < r := by linarith
    rw [agree y short.le]
    exact ⟨member y, minimum y (eligible y near)⟩
  · rintro A B ⟨x,hx,hA⟩ ⟨y,hy,hB⟩
    have nearA : infDist A X < r / 3 := (infDist_le_dist_of_mem hx).trans_lt hA
    have nearB : infDist B X < r / 3 := (infDist_le_dist_of_mem hy).trans_lt hB
    rw [agree A nearA.le, agree B nearB.le]
    exact lip A B (eligible A (by linarith)) (eligible B (by linarith))

theorem exists_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ R : C(HSpace n, HSpace n), ∃ δ : ℝ,
      0 < δ ∧ X = equationLocus P ∧ (∀ x ∈ X, R x = x) ∧
      ∀ x ∈ X, ∀ y, dist y x < δ → R y ∈ X ∧
        ∀ B, B = R y ↔ B ∈ equationLocus P ∧
          ∀ C ∈ equationLocus P, squaredDistance y B ≤ squaredDistance y C := by
  obtain ⟨P,R,δ,hδ,locus,fixed,minimizes,_⟩ := exists_retraction_controlled hX
  exact ⟨P,R,δ,hδ,locus,fixed,minimizes⟩

end W863ClosestTube

-- W863Avoidance
/- # Simultaneous hyperplane avoidance on certified projective supports -/

namespace W863Avoidance

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

abbrev Coeffs (n k : ℕ) := Fin (k+1) × Fin (n+1)

/-- The hyperplane-tuple condition used verbatim in the registered definition. -/
def Avoids {n k : ℕ} (Y : Set (HSpace n)) (u : Coeffs n k → ℂ) : Prop :=
  ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
    ∃ j : Fin (k+1), (∑ i, u (j,i) * z i) ≠ 0

/-- A nonempty principal open set of tuples whose common hyperplane section misses Y. -/
def Certified {n : ℕ} (k : ℕ) (Y : Set (HSpace n)) : Prop :=
  ∃ p : MvPolynomial (Coeffs n k) ℂ, p ≠ 0 ∧
    ∀ u : Coeffs n k → ℂ, MvPolynomial.eval u p ≠ 0 → Avoids Y u

/-- A finite product of nonzero complex polynomials has a common nonvanishing
evaluation, with every coefficient drawn from its own prescribed infinite set. -/
theorem common_nonzero_on_box {σ ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℂ)
    (h : ∀ i ∈ s, p i ≠ 0) (A : σ → Set ℂ) (infinite : ∀ j, (A j).Infinite) :
    ∃ u : σ → ℂ, (∀ j, u j ∈ A j) ∧ ∀ i ∈ s, MvPolynomial.eval u (p i) ≠ 0 := by
  classical
  let product := ∏ i ∈ s, p i
  have nonzero : product ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  by_contra! absent
  apply nonzero
  apply MvPolynomial.funext_set A infinite
  intro u hu
  obtain ⟨i, his, hi⟩ := absent u (fun j => hu j (Set.mem_univ j))
  change MvPolynomial.eval u (∏ i ∈ s, p i) = MvPolynomial.eval u 0
  rw [map_zero, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero his hi

/-- Even natural-number coefficients suffice for every finite family of
nonzero polynomial certificates over the complex numbers. -/
theorem common_natural_tuple {σ ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℂ)
    (h : ∀ i ∈ s, p i ≠ 0) :
    ∃ u : σ → ℕ, ∀ i ∈ s, MvPolynomial.eval (fun j => (u j : ℂ)) (p i) ≠ 0 := by
  classical
  have inf : (Set.range (fun a : ℕ => (a : ℂ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨v, grid, nonzero⟩ :=
    common_nonzero_on_box s p h (fun _ => Set.range (fun a : ℕ => (a : ℂ))) (fun _ => inf)
  choose u hu using grid
  have same : (fun j => (u j : ℂ)) = v := funext hu
  exact ⟨u, by simpa only [same] using nonzero⟩

theorem common_avoiding_tuple {n k : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (HSpace n)) (cert : ∀ i ∈ s, Certified k (Y i)) :
    ∃ u : Coeffs n k → ℕ, ∀ i ∈ s, Avoids (Y i) (fun j => (u j : ℂ)) := by
  classical
  let I := {i // i ∈ s}
  have localCert : ∀ i : I, Certified k (Y i.val) := fun i => cert i.val i.property
  choose p hp good using localCert
  obtain ⟨u, hu⟩ := common_natural_tuple (Finset.univ : Finset I) p (fun i _ => hp i)
  exact ⟨u, fun i hi => good ⟨i,hi⟩ _ (hu ⟨i,hi⟩ (Finset.mem_univ _))⟩

/-- Finite unions of certified supports obey the same dimension bound, using
one tuple for all components. Algebraicity of a union comes from canonical R1. -/
theorem smallSupport_finset_union {n k : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (HSpace n)) (alg : ∀ i ∈ s, ProjAlg n (Y i))
    (cert : ∀ i ∈ s, Certified k (Y i)) :
    SmallSupport n k (⋃ i ∈ s, Y i) := by
  classical
  have algebraic : ∀ t : Finset ι, (∀ i ∈ t, ProjAlg n (Y i)) →
      ProjAlg n (⋃ i ∈ t, Y i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa using OMA.R_wp_hodge_conjecture_R1.projAlg_empty n
    | @insert i t hi ih =>
      intro ht
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact OMA.R_wp_hodge_conjecture_R1.projAlg_union (ht i (Finset.mem_insert_self _ _))
        (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)))
  obtain ⟨u, hu⟩ := common_avoiding_tuple s Y cert
  refine ⟨algebraic s alg, fun j i => (u (j,i) : ℂ), ?_⟩
  intro z hz hy
  obtain ⟨i, hi, hY⟩ : ∃ i ∈ s, projPt z ∈ Y i := by simpa using hy
  exact hu i hi z hz hY

end W863Avoidance

-- W863PowerAvoidance
/- # Recover the registered hyperplane witness from a homogeneous ideal certificate -/

namespace W863PowerAvoidance

open OMA.S_wp_hodge_conjecture W863Avoidance
open scoped BigOperators

/-- The linear homogeneous polynomial associated with one hyperplane normal. -/
noncomputable def hyperplane {n : ℕ} (v : Fin (n+1) → ℂ) :
    MvPolynomial (Fin (n+1)) ℂ :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

theorem eval_hyperplane {n : ℕ} (v z : Fin (n+1) → ℂ) :
    MvPolynomial.eval z (hyperplane v) = ∑ i, v i * z i := by
  simp [hyperplane]

/-- Avoidance descends through the nonzero scalar relating two representatives
of the same rank-one projective point. -/
theorem avoids_of_no_common_solution {n k : ℕ} (Y : Set (HSpace n))
    (P : Set (MvPolynomial (Fin (n+1)) ℂ)) (u : Coeffs n k → ℂ)
    (rep : ∀ x ∈ Y, ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∀ p ∈ P, MvPolynomial.eval w p = 0)
    (no_common : ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (∀ p ∈ P, MvPolynomial.eval w p = 0) →
      ∃ j : Fin (k+1), (∑ i, u (j,i) * w i) ≠ 0) :
    Avoids Y u := by
  intro z hz hY
  obtain ⟨w, hw, heq, zero⟩ := rep _ hY
  obtain ⟨a, ha, hzw⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hz hw).mp heq.symm
  obtain ⟨j, hj⟩ := no_common w hw zero
  refine ⟨j, ?_⟩
  have scale : (∑ i, u (j,i) * z i) = a * ∑ i, u (j,i) * w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hzw i]
    ring
  rw [scale]
  exact mul_ne_zero ha hj

/-- Coordinate-power membership in the equations-plus-hyperplanes ideal prevents
any nonzero common solution. The exponent may also be zero. -/
theorem avoids_of_coordinate_powers {n k : ℕ} (Y : Set (HSpace n))
    (P : Set (MvPolynomial (Fin (n+1)) ℂ)) (u : Coeffs n k → ℂ) (D : ℕ)
    (rep : ∀ x ∈ Y, ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∀ p ∈ P, MvPolynomial.eval w p = 0)
    (powers : ∀ i : Fin (n+1), (MvPolynomial.X i)^D ∈
      Ideal.span (P ∪ Set.range (fun j : Fin (k+1) => hyperplane (fun a => u (j,a))))) :
    Avoids Y u := by
  apply avoids_of_no_common_solution Y P u rep
  intro w hw eqs
  by_contra! allzero
  let ev := (MvPolynomial.eval w : MvPolynomial (Fin (n+1)) ℂ →+* ℂ)
  have vanishes : Ideal.span (P ∪ Set.range (fun j : Fin (k+1) =>
      hyperplane (fun a => u (j,a)))) ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro p (hp | ⟨j, rfl⟩)
    · exact eqs p hp
    · change MvPolynomial.eval w (hyperplane (fun a => u (j,a))) = 0
      rw [eval_hyperplane]
      exact allzero j
  apply hw
  funext i
  have zero : ev ((MvPolynomial.X i)^D) = 0 := vanishes (powers i)
  have power : w i ^ D = 0 := by simpa [ev] using zero
  by_contra ne
  exact (pow_ne_zero D (show w i ≠ 0 from ne)) power

end W863PowerAvoidance

-- W863SpanningDeterminant
/-
# A determinant for persistence of a finite-dimensional spanning certificate

The rows are finite. The family of polynomial columns can be infinite:
each right-inverse column is a finitely supported linear combination.
At the original parameter the determinant is one. At all parameters where
it stays nonzero, the evaluated columns still span the full coordinate space.
-/

namespace W863SpanningDeterminant

variable {K P I J : Type*} [Field K]

/-- Evaluate a family of polynomial columns and take their finite linear combinations. -/
noncomputable def specialize (columns : J → I → MvPolynomial P K) (x : P → K) :
    (J →₀ K) →ₗ[K] (I → K) :=
  Finsupp.linearCombination K (fun j i => MvPolynomial.eval x (columns j i))

/-- Columns obtained by applying a linear map to a proposed right inverse on a basis. -/
def valueMatrix {M : Type*} [AddCommGroup M] [Module K M]
    (φ : M →ₗ[K] (I → K)) (w : I → M) : Matrix I I K :=
  Matrix.of fun i j => φ (w j) i

/-- Each entry combines polynomial columns with the fixed finite coefficients
of one witness from the good parameter. -/
noncomputable def witnessMatrix (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K)) :
    Matrix I I (MvPolynomial P K) :=
  Matrix.of fun i j => (w j).sum (fun a c => MvPolynomial.C c * columns a i)

variable [Fintype I] [DecidableEq I]

theorem eval_witnessMatrix (columns : J → I → MvPolynomial P K)
    (w : I → (J →₀ K)) (x : P → K) :
    (MvPolynomial.eval x).mapMatrix (witnessMatrix columns w) =
      valueMatrix (specialize columns x) w := by
  ext i j
  change MvPolynomial.eval x ((w j).sum fun a c => MvPolynomial.C c * columns a i) =
    specialize columns x (w j) i
  simp [specialize, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, smul_eq_mul]

/-- Determinant polynomial attached to the given finite combinations. -/
noncomputable def certificate (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K)) :
    MvPolynomial P K :=
  (witnessMatrix columns w).det

theorem eval_certificate (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K)) (x : P → K) :
    MvPolynomial.eval x (certificate columns w) = (valueMatrix (specialize columns x) w).det :=
  ((MvPolynomial.eval x).map_det (witnessMatrix columns w)).trans
    (congrArg Matrix.det (eval_witnessMatrix columns w x))

/-- Invertibility of a square matrix of elements of the image implies surjectivity. -/
theorem surjective_of_value_det {M : Type*} [AddCommGroup M] [Module K M]
    (φ : M →ₗ[K] (I → K)) (w : I → M) (hd : (valueMatrix φ w).det ≠ 0) :
    Function.Surjective φ := by
  let A := valueMatrix φ w
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have hr : LinearMap.range A.mulVecLin ≤ LinearMap.range φ := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨w j, rfl⟩
  intro v
  have hv : v ∈ LinearMap.range A.mulVecLin := by
    refine ⟨(A⁻¹).mulVec v, ?_⟩
    change A.mulVec ((A⁻¹).mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  exact hr hv

/-- The explicit determinant equals one at the certified tuple, is nonzero as a polynomial,
and enforces spanning throughout its nonvanishing locus. -/
theorem certificate_spans (columns : J → I → MvPolynomial P K) (w : I → (J →₀ K))
    (good : P → K) (hgood : valueMatrix (specialize columns good) w = 1) :
    MvPolynomial.eval good (certificate columns w) = 1 ∧ certificate columns w ≠ 0 ∧
      ∀ x : P → K, MvPolynomial.eval x (certificate columns w) ≠ 0 →
        Function.Surjective (specialize columns x) := by
  have h1 : MvPolynomial.eval good (certificate columns w) = 1 := by
    rw [eval_certificate, hgood, Matrix.det_one]
  refine ⟨h1, ?_, ?_⟩
  · intro hzero
    rw [hzero, map_zero] at h1
    exact zero_ne_one h1
  · intro x hx
    apply surjective_of_value_det (specialize columns x) w
    rwa [← eval_certificate]

/-- A spanning family at one tuple admits a polynomial certificate without specifying a minor. -/
theorem exists_spanning_polynomial (columns : J → I → MvPolynomial P K)
    (good : P → K) (hgood : Function.Surjective (specialize columns good)) :
    ∃ p : MvPolynomial P K, MvPolynomial.eval good p = 1 ∧ p ≠ 0 ∧
      ∀ x : P → K, MvPolynomial.eval x p ≠ 0 → Function.Surjective (specialize columns x) := by
  let w : I → (J →₀ K) := fun j => Classical.choose (hgood ((1 : Matrix I I K).col j))
  refine ⟨certificate columns w, certificate_spans columns w good ?_⟩
  ext i j
  exact congrFun (Classical.choose_spec (hgood ((1 : Matrix I I K).col j))) i

end W863SpanningDeterminant

-- W863MacaulayDeterminant
/-
# Polynomial coefficient certificates for the hyperplane tuple

The coefficient of a fixed equation column is constant in the tuple.
For a hyperplane column the coefficient is a linear polynomial in the
coordinates of that hyperplane. Thus a spanning certificate in one degree
persists wherever its determinant is nonzero.
-/

namespace W863MacaulayDeterminant

open W863Macaulay W863SpanningDeterminant
open scoped BigOperators

/-- Coefficients of the degree-`D` columns as polynomials in the hyperplane parameters. -/
noncomputable def entry {n k D : ℕ} {P : Set (Poly n)} :
    Column P k D → DegreeIndex n D → MvPolynomial (Fin (k + 1) × Fin (n + 1)) ℂ
  | .equation g m _ _ _ _ _ _, r => MvPolynomial.C (MvPolynomial.coeff r.val (m * g))
  | .plane j m _ _ _, r => ∑ i : Fin (n + 1),
      MvPolynomial.X (j, i) * MvPolynomial.C (MvPolynomial.coeff r.val (m * MvPolynomial.X i))

theorem eval_entry {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (a : Column P k D) (r : DegreeIndex n D) :
    MvPolynomial.eval u (entry a r) = MvPolynomial.coeff r.val (columnValue u a) := by
  cases a with
  | equation g m hg dg dm hgd hmd hs => exact MvPolynomial.eval_C (f := u) _
  | plane j m dm hmd hs =>
    change MvPolynomial.eval u (∑ i : Fin (n + 1),
      MvPolynomial.X (j, i) * MvPolynomial.C (MvPolynomial.coeff r.val (m * MvPolynomial.X i))) =
      MvPolynomial.coeff r.val (m * linearForm (fun i => u (j, i)))
    rw [map_sum, linearForm, Finset.mul_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_left_comm m,
      MvPolynomial.coeff_C_mul]

theorem specialize_coeff {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (w : Column P k D →₀ ℂ) (r : DegreeIndex n D) :
    specialize entry u w r =
      MvPolynomial.coeff r.val (Finsupp.linearCombination ℂ (columnValue u) w) := by
  classical
  simp only [specialize, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, eval_entry, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]

/-- Surjectivity of the evaluated matrix represents each homogeneous polynomial
as an actual polynomial combination, including its coefficients outside degree `D`. -/
theorem represent_homogeneous {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (hsurj : Function.Surjective (specialize (entry (P := P) (D := D)) u))
    (f : Poly n) (hf : f.IsHomogeneous D) :
    ∃ w : Column P k D →₀ ℂ, Finsupp.linearCombination ℂ (columnValue u) w = f := by
  classical
  obtain ⟨w, hw⟩ := hsurj (fun r : DegreeIndex n D => MvPolynomial.coeff r.val f)
  refine ⟨w, ?_⟩
  have hcomb : (Finsupp.linearCombination ℂ (columnValue u) w).IsHomogeneous D := by
    change (∑ a ∈ w.support, w a • columnValue u a) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ D
    apply Submodule.sum_mem
    intro a _
    exact (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ D).smul_mem _ (columnValue_homogeneous u a)
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = D
  · let r : DegreeIndex n D := ⟨e, he⟩
    exact (specialize_coeff u w r).symm.trans (congrFun hw r)
  · exact (hcomb.coeff_eq_zero he).trans (hf.coeff_eq_zero he).symm

private theorem column_mem {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (a : Column P k D) :
    columnValue u a ∈ augmentedIdeal P u := by
  cases a with
  | equation g m hg dg dm hgd hmd hs =>
    exact Ideal.mul_mem_left _ m (Ideal.subset_span (Or.inl hg))
  | plane j m dm hmd hs =>
    exact Ideal.mul_mem_left _ m (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

/-- All coordinate powers of the selected degree belong to the specialized ideal. -/
theorem powers_mem_of_surjective {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (hsurj : Function.Surjective (specialize (entry (P := P) (D := D)) u))
    (q : Fin (n + 1)) :
    (MvPolynomial.X q : Poly n) ^ D ∈ augmentedIdeal P u := by
  classical
  let I := augmentedIdeal P u
  obtain ⟨w, hw⟩ := represent_homogeneous u hsurj ((MvPolynomial.X q : Poly n) ^ D)
    (MvPolynomial.isHomogeneous_X_pow q D)
  rw [← hw]
  change (∑ a ∈ w.support, w a • columnValue u a) ∈ I
  apply I.sum_mem
  intro a _
  rw [MvPolynomial.smul_eq_C_mul]
  exact I.mul_mem_left _ (column_mem u a)

/-- Monomial identities give a finite right-inverse witness at the original tuple. -/
theorem normalized_witness {n k D : ℕ} {P : Set (Poly n)}
    [DecidableEq (DegreeIndex n D)] (good : Parameters n k)
    (hgood : ∀ r : DegreeIndex n D, ∃ w : Column P k D →₀ ℂ,
      Finsupp.linearCombination ℂ (columnValue good) w = MvPolynomial.monomial r.val 1) :
    ∃ w : DegreeIndex n D → (Column P k D →₀ ℂ),
      valueMatrix (specialize entry good) w = 1 := by
  classical
  let w : DegreeIndex n D → (Column P k D →₀ ℂ) := fun j => Classical.choose (hgood j)
  refine ⟨w, ?_⟩
  ext i j
  change specialize entry good (w j) i = (1 : Matrix (DegreeIndex n D) (DegreeIndex n D) ℂ) i j
  rw [specialize_coeff, Classical.choose_spec (hgood j)]
  by_cases h : i = j
  · subst j
    simp
  · have hv : j.val ≠ i.val := fun eq => h (Subtype.ext eq.symm)
    rw [MvPolynomial.coeff_monomial, if_neg hv, Matrix.one_apply_ne h]

/-- The monomial identities at the original tuple give a single determinant whose
nonvanishing forces every coordinate power into the equation and hyperplane ideal. -/
theorem neighborhood_of_spanning {n k D : ℕ} {P : Set (Poly n)} (good : Parameters n k)
    (hgood : ∀ r : DegreeIndex n D, ∃ w : Column P k D →₀ ℂ,
      Finsupp.linearCombination ℂ (columnValue good) w = MvPolynomial.monomial r.val 1) :
    ∃ p : MvPolynomial (Fin (k + 1) × Fin (n + 1)) ℂ,
      MvPolynomial.eval good p = 1 ∧ p ≠ 0 ∧
      ∀ u : Parameters n k, MvPolynomial.eval u p ≠ 0 → ∀ q : Fin (n + 1),
        (MvPolynomial.X q : Poly n) ^ D ∈ augmentedIdeal P u := by
  classical
  let : Fintype (DegreeIndex n D) := Fintype.ofFinite _
  obtain ⟨w, hbase⟩ := normalized_witness good hgood
  obtain ⟨h1, hn, hspan⟩ := certificate_spans entry w good hbase
  exact ⟨certificate entry w, h1, hn, fun u hu q =>
    powers_mem_of_surjective u (hspan u hu) q⟩

end W863MacaulayDeterminant

-- W863CertifiedSupports
/- # The registered support bound is closed under finite unions -/

namespace W863CertifiedSupports

open OMA.S_wp_hodge_conjecture W863Avoidance
open scoped BigOperators

/-- Every avoiding tuple on a projective algebraic set has a polynomial
neighborhood of avoiding tuples, normalized to one at the original tuple. -/
theorem certificate_at {n k : ℕ} (Y : Set (HSpace n)) (alg : ProjAlg n Y)
    (u : Coeffs n k → ℂ) (avoids : Avoids Y u) :
    ∃ p : MvPolynomial (Coeffs n k) ℂ, MvPolynomial.eval u p = 1 ∧ p ≠ 0 ∧
      ∀ v : Coeffs n k → ℂ, MvPolynomial.eval v p ≠ 0 → Avoids Y v := by
  obtain ⟨P, hom, cut⟩ := alg
  have defines : ∀ z : Fin (n+1) → ℂ, z ≠ 0 →
      (∀ g ∈ P, MvPolynomial.eval z g = 0) → projPt z ∈ Y :=
    fun z hz zeros => (cut (projPt z)).mpr ⟨z, hz, rfl, zeros⟩
  obtain ⟨D, spans⟩ := W863Macaulay.spanning_at_good P Y u hom defines avoids
  obtain ⟨p, normalized, nonzero, region⟩ :=
    W863MacaulayDeterminant.neighborhood_of_spanning u spans
  refine ⟨p, normalized, nonzero, ?_⟩
  intro v hv
  apply W863PowerAvoidance.avoids_of_coordinate_powers Y P v D (fun x hx => (cut x).mp hx)
  exact region v hv

theorem certified_of_smallSupport {n k : ℕ} {Y : Set (HSpace n)}
    (hY : SmallSupport n k Y) : Certified k Y := by
  obtain ⟨alg, L, hL⟩ := hY
  let u : Coeffs n k → ℂ := fun ji => L ji.1 ji.2
  obtain ⟨p, _, ne, region⟩ := certificate_at Y alg u hL
  exact ⟨p, ne, region⟩

/-- The dimension test in the Hodge registration can always be witnessed by
hyperplanes with natural-number coefficients, even for complex supports. -/
theorem smallSupport_iff_natural {n k : ℕ} (Y : Set (HSpace n)) :
    SmallSupport n k Y ↔ ProjAlg n Y ∧ ∃ u : Coeffs n k → ℕ,
      Avoids Y (fun j => (u j : ℂ)) := by
  constructor
  · intro h
    obtain ⟨p, nonzero, good⟩ := certified_of_smallSupport h
    obtain ⟨u, hu⟩ := common_natural_tuple (Finset.univ : Finset Unit) (fun _ => p)
      (fun _ _ => nonzero)
    exact ⟨h.1, u, good _ (hu () (Finset.mem_univ _))⟩
  · rintro ⟨alg, u, avoids⟩
    exact ⟨alg, fun j i => (u (j,i) : ℂ), avoids⟩

/-- Finite unions preserve the same registered complex dimension bound. -/
theorem smallSupport_finset {n k : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (HSpace n)) (small : ∀ i ∈ s, SmallSupport n k (Y i)) :
    SmallSupport n k (⋃ i ∈ s, Y i) :=
  smallSupport_finset_union s Y (fun i hi => (small i hi).1)
    (fun i hi => certified_of_smallSupport (small i hi))

theorem smallSupport_union {n k : ℕ} {A B : Set (HSpace n)}
    (hA : SmallSupport n k A) (hB : SmallSupport n k B) : SmallSupport n k (A ∪ B) := by
  classical
  obtain ⟨p, hp, goodA⟩ := certified_of_smallSupport hA
  obtain ⟨q, hq, goodB⟩ := certified_of_smallSupport hB
  have witness : ∃ u : Coeffs n k → ℂ, MvPolynomial.eval u (p*q) ≠ 0 := by
    by_contra! zero
    apply mul_ne_zero hp hq
    exact MvPolynomial.funext (fun u => by simpa only [map_zero] using zero u)
  obtain ⟨u, hu⟩ := witness
  rw [map_mul] at hu
  have hp' : MvPolynomial.eval u p ≠ 0 := fun eq => hu (by rw [eq, zero_mul])
  have hq' : MvPolynomial.eval u q ≠ 0 := fun eq => hu (by rw [eq, mul_zero])
  refine ⟨OMA.R_wp_hodge_conjecture_R1.projAlg_union hA.1 hB.1,
    fun j i => u (j,i), ?_⟩
  intro z hz h
  exact h.elim (fun h => goodA u hp' z hz h) (fun h => goodB u hq' z hz h)

end W863CertifiedSupports

-- W863FiniteNet
/- Finite barycentric coordinates on a compact metric space from a half-radius
net. Positive coordinates are precisely the centers of the open balls
containing the point. -/

namespace W863FiniteNet

open Set Metric
open scoped BigOperators

variable {E : Type*} [PseudoMetricSpace E]

structure Net (X : Set E) (δ : ℝ) where
  centers : Finset E
  inside : (centers : Set E) ⊆ X
  near : ∀ x ∈ X, ∃ a ∈ centers, dist x a < δ / 2

/-- Compactness selects the centers from X, so this includes the empty case. -/
theorem exists_net {X : Set E} (compact : IsCompact X) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Net X δ) := by
  obtain ⟨C, inside, cover⟩ := compact.elim_nhds_subcover (fun x => ball x (δ / 2))
    (fun _ _ => ball_mem_nhds _ (half_pos hδ))
  refine ⟨⟨C, fun _ ha => inside _ ha, ?_⟩⟩
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp (cover hx)
  obtain ⟨hC, hball⟩ := mem_iUnion.mp ha
  exact ⟨a, hC, hball⟩

namespace Net

variable {X : Set E} {δ : ℝ} (P : Net X δ)

theorem centers_nonempty_iff : P.centers.Nonempty ↔ X.Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, P.inside ha⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha, _⟩ := P.near x hx
    exact ⟨a, ha⟩

noncomputable def tent (δ : ℝ) (x a : E) : ℝ := max 0 (δ - dist x a)

theorem tent_pos_iff (δ : ℝ) (x a : E) : 0 < tent δ x a ↔ dist x a < δ := by
  simp [tent]

noncomputable def mass (x : X) : ℝ := ∑ i : ↥P.centers, tent δ x.val i.val

theorem mass_pos (hδ : 0 < δ) (x : X) : 0 < P.mass x := by
  obtain ⟨a, ha, hnear⟩ := P.near x.val x.property
  let i : ↥P.centers := ⟨a, ha⟩
  have pos : 0 < tent δ x.val i.val := (tent_pos_iff _ _ _).mpr (hnear.trans (half_lt_self hδ))
  exact pos.trans_le (Finset.single_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset ↥P.centers)) =>
      (le_max_left 0 (δ - dist x.val b.val) : 0 ≤ tent δ x.val b.val))
    (Finset.mem_univ i))

theorem continuous_mass : Continuous P.mass := by
  unfold mass tent
  fun_prop

/-- Normalized nonnegative tents form a continuous map to a single finite
standard simplex. No positive lower bound on the density is chosen. -/
noncomputable def coordinates (hδ : 0 < δ) : C(X, _root_.stdSimplex ℝ ↥P.centers) where
  toFun x := ⟨fun i => tent δ x.val i.val / P.mass x,
    fun i => div_nonneg (le_max_left _ _) (P.mass_pos hδ x).le, by
      rw [← Finset.sum_div]
      exact div_self (P.mass_pos hδ x).ne'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.div _ P.continuous_mass (fun x => (P.mass_pos hδ x).ne')
    unfold tent
    fun_prop

theorem coordinates_pos_iff (hδ : 0 < δ) (x : X) (i : ↥P.centers) :
    0 < (P.coordinates hδ x).val i ↔ dist x.val i.val < δ := by
  change 0 < tent δ x.val i.val / P.mass x ↔ _
  rw [lt_div_iff₀ (P.mass_pos hδ x), zero_mul, tent_pos_iff]

/-- Every pair in the active face has distance strictly smaller than twice
the radius, by the common point x in the two open balls. -/
theorem pair_dist_lt (hδ : 0 < δ) (x : X) (i j : ↥P.centers)
    (hi : 0 < (P.coordinates hδ x).val i) (hj : 0 < (P.coordinates hδ x).val j) :
    dist i.val j.val < 2 * δ := by
  have di := (P.coordinates_pos_iff hδ x i).mp hi
  have dj := (P.coordinates_pos_iff hδ x j).mp hj
  rw [dist_comm x.val i.val] at di
  calc
    _ ≤ dist i.val x.val + dist x.val j.val := dist_triangle _ _ _
    _ < δ + δ := add_lt_add di dj
    _ = _ := by linarith

end Net

/-- Choose a center within half the radius for every point of a nonempty set. -/
theorem quantizer {X : Set E} {δ : ℝ}
    (P : Net X δ) (hne : X.Nonempty) :
    ∃ Q : E → ↥P.centers, ∀ x ∈ X, dist (Q x).val x < δ / 2 := by
  classical
  have select (x : E) (hx : x ∈ X) : ∃ i : ↥P.centers, dist i.val x < δ / 2 := by
    obtain ⟨a, ha, near⟩ := P.near x hx
    exact ⟨⟨a, ha⟩, (dist_comm a x).trans_lt near⟩
  obtain ⟨v, hv⟩ := P.centers_nonempty_iff.mpr hne
  let Q : E → ↥P.centers := fun x =>
    if hx : x ∈ X then Classical.choose (select x hx) else ⟨v, hv⟩
  refine ⟨Q, fun x hx => ?_⟩
  simpa only [Q, dif_pos hx] using Classical.choose_spec (select x hx)

end W863FiniteNet

-- W863SingularSimplex
/- Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

theorem face_simplexEquiv_symm {n : ℕ} (s : Simplex (n + 1) E) (i : Fin (n + 2)) :
    (singularSet E).δ i ((simplexEquiv (n + 1) E).symm s) =
      (simplexEquiv n E).symm (simplexFace s i) := by
  apply (simplexEquiv n E).injective
  simp only [simplexEquiv_face, Equiv.apply_symm_apply]

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q

/-- Alternating rational face map in the finitely supported model on Mathlib's simplices. -/
noncomputable def singularBoundary (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex (n + 1) E →₀ ℚ) →ₗ[ℚ] (SingularSimplex n E →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun s =>
    ∑ i : Fin (n + 2), Finsupp.single ((singularSet E).δ i s) ((-1 : ℚ) ^ i.val)

/-- The coefficient and orientation conventions agree on every chain. -/
theorem boundary_commutes (n : ℕ) :
    (chainEquiv n E).toLinearMap.comp (singularBoundary n E) =
      (boundary n).comp (chainEquiv (n + 1) E).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s q
  change chainEquiv n E (singularBoundary n E (Finsupp.single s q)) =
    boundary n (chainEquiv (n + 1) E (Finsupp.single s q))
  rw [chainEquiv_single, singularBoundary, Finsupp.linearCombination_single, boundary,
    Finsupp.linearCombination_single, map_smul, map_sum]
  simp only [chainEquiv_single, simplexEquiv_face]

/-- Mathlib's actual categorical differential, written with the registered simplex faces. -/
theorem generator_d {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    (R : C) {n : ℕ} (s : Simplex (n + 1) E) :
    (singularSet E).ιChainComplex ((simplexEquiv (n + 1) E).symm s) ≫
        ((singularSet E).chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (singularSet E).ιChainComplex ((simplexEquiv n E).symm (simplexFace s i)) := by
  simpa only [face_simplexEquiv_symm] using
    (singularSet E).ιChainComplex_d R ((simplexEquiv (n + 1) E).symm s)

end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- This is Mathlib's singular chain functor evaluated at the space and at ℚ. -/
theorem rationalComplex_eq_functor (E : Type) [TopologicalSpace E] :
    rationalComplex E =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficients).obj
        (TopCat.of E) :=
  rfl

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]

/-- Elementwise form of the differential square. -/
theorem differential_apply (n : ℕ) (x : (rationalComplex E).X (n + 1)) :
    (degreeIso n E).hom ((rationalComplex E).d (n + 1) n x) =
      boundary n ((degreeIso (n + 1) E).hom x) :=
  ConcreteCategory.congr_hom (differential_commutes (E := E) n) x

end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c

/-- The objects and consecutive differentials are the original definitions. -/
noncomputable abbrev registeredComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (Chain n E)) (fun n => registeredD n E)
    (fun n => boundary_square (E := E) n)

theorem registeredComplex_d (n : ℕ) :
    (registeredComplex E).d (n + 1) n = registeredD n E :=
  ChainComplex.of_d (fun j => ModuleCat.of ℚ (Chain j E)) (fun j => registeredD j E) n

/-- A genuine isomorphism of chain complexes, not only a family of object isomorphisms. -/
noncomputable def chainIso (E : Type) [TopologicalSpace E] :
    rationalComplex E ≅ registeredComplex E :=
  HomologicalComplex.Hom.isoOfComponents (fun n => degreeIso n E) (by
    intro i j h
    change j + 1 = i at h
    subst i
    rw [registeredComplex_d]
    exact (differential_commutes (E := E) j).symm)

/-- The registered complex computes the usual ℚ-valued singular homology of the space. -/
noncomputable def homologyIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj coefficients).obj
        (TopCat.of E) ≅ (registeredComplex E).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso (chainIso E)

end W863SingularHomology

-- W863PrismTransport
/- Transfer the simplicial prism, with its signed generators, to the literal
rational chain and boundary operators of the registered conjecture. -/
namespace W863PrismTransport

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_wp_hodge_conjecture W863SingularSimplex W863SingularChains W863SingularHomology
open scoped BigOperators

variable {E : Type} [TopologicalSpace E]
variable {f g : singularSet E ⟶ singularSet E}

noncomputable def endpointMap (f : singularSet E ⟶ singularSet E) :
    registeredComplex E ⟶ registeredComplex E :=
  ((chainIso E).inv ≫ SSet.chainComplexMap f coefficients) ≫ (chainIso E).hom

noncomputable def endpoint (f : singularSet E ⟶ singularSet E) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E := ((endpointMap f).f j).hom

noncomputable def transported (H : SSet.Homotopy f g) :
    _root_.Homotopy (endpointMap f) (endpointMap g) :=
  ((H.chainComplexMap coefficients).compLeft (chainIso E).inv).compRight (chainIso E).hom

noncomputable def prism (H : SSet.Homotopy f g) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j+1) E := ((transported H).hom j (j+1)).hom

noncomputable def piece (H : SSet.Homotopy f g) {j : ℕ} (i : Fin (j+1))
    (s : Simplex j E) : Simplex (j+1) E :=
  simplexEquiv (j+1) E (H.toSimplicialObjectHomotopy.h i ((simplexEquiv j E).symm s))

private theorem incl_inv {j : ℕ} (s : SingularSimplex j E) :
    registeredι (simplexEquiv j E s) ≫ (degreeIso j E).inv =
      (singularSet E).ιChainComplex (R := coefficients) s := by
  rw [← ι_degreeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem incl_index {p q : ℕ} (u : SingularSimplex p E ⟶ SingularSimplex q E)
    (s : SingularSimplex p E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (sigmaConst.obj coefficients).map u =
      (singularSet E).ιChainComplex (R := coefficients) (u s) := by
  change Sigma.ι (fun _ : SingularSimplex p E => coefficients) s ≫
    Sigma.map' (f := fun _ : SingularSimplex p E => coefficients)
      (g := fun _ : SingularSimplex q E => coefficients) u (fun _ => 𝟙 coefficients) =
    Sigma.ι (fun _ : SingularSimplex q E => coefficients) (u s)
  rw [Sigma.ι_comp_map', Category.id_comp]

theorem endpoint_single (f : singularSet E ⟶ singularSet E) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    endpoint f j (Finsupp.single s a) =
      Finsupp.single (simplexEquiv j E (f.app _ ((simplexEquiv j E).symm s))) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  have h : registeredι (simplexEquiv j E t) ≫ (endpointMap f).f j =
      registeredι (simplexEquiv j E (f.app _ t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (SSet.chainComplexMap f coefficients).f j) ≫
      (degreeIso j E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, SSet.ι_chainComplexMap_f, ι_degreeIso]
  rw [Equiv.symm_apply_apply]
  have value := congrArg (fun u : coefficients ⟶ ModuleCat.of ℚ (Chain j E) => u.hom a) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, endpoint] using value

private theorem signed_comp {A B C D : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (l : A ⟶ B) (m : I → (B ⟶ C)) (r : C ⟶ D) (w : I → ℤ) :
    (l ≫ (-∑ i, w i • m i)) ≫ r = -∑ i, w i • ((l ≫ m i) ≫ r) := by
  rw [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

private theorem signed_apply {A B : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (m : I → (A ⟶ B)) (w : I → ℤ) (a : A) :
    (-∑ i, w i • m i).hom a = -∑ i, w i • (m i).hom a := by
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

theorem prism_single (H : SSet.Homotopy f g) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    prism H j (Finsupp.single s a) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • Finsupp.single (piece H i s) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  let h := H.toSimplicialObjectHomotopy
  have signed : (H.chainComplexMap coefficients).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • (sigmaConst.obj coefficients).map (h.h i) :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq (h.whiskerRight (sigmaConst.obj coefficients)) j
  have eqn : registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • registeredι (simplexEquiv (j+1) E (h.h i t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (H.chainComplexMap coefficients).hom j (j+1)) ≫
      (degreeIso (j+1) E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, signed]
    have dist := signed_comp (A := coefficients)
      (B := (sigmaConst.obj coefficients).obj (SingularSimplex j E))
      (C := (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E))
      ((singularSet E).ιChainComplex (R := coefficients) t)
      (fun i : Fin (j+1) => (sigmaConst.obj coefficients).map (h.h i))
      (degreeIso (j+1) E).hom (fun i => (-1 : ℤ)^i.val)
    calc
      _ = -∑ i : Fin (j+1), (-1 : ℤ)^i.val •
          (((singularSet E).ιChainComplex (R := coefficients) t ≫
            (sigmaConst.obj coefficients).map (h.h i)) ≫ (degreeIso (j+1) E).hom) := dist
      _ = _ := by
        exact congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) => -q)
          (Finset.sum_congr rfl fun i _ =>
            congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) =>
              (-1 : ℤ)^i.val • q)
              ((congrArg (fun q : coefficients ⟶
                  (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E) =>
                    q ≫ (degreeIso (j+1) E).hom)
                (incl_index (h.h i) t)).trans (ι_degreeIso (h.h i t))))
  change (registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1)).hom a = _
  rw [eqn, signed_apply]
  simp only [piece, h, Equiv.symm_apply_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply]

theorem boundary_zero (H : SSet.Homotopy f g) (c : Chain 0 E) :
    boundary 0 (prism H 0 c) = endpoint f 0 c - endpoint g 0 c := by
  have comm := (transported H).comm 0
  rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex,
    registeredComplex_d] at comm
  have eqn : endpoint f 0 c = boundary 0 (prism H 0 c) + endpoint g 0 c := by
    have val := congrArg (fun u : (registeredComplex E).X 0 ⟶ (registeredComplex E).X 0 =>
        u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

theorem boundary_succ (H : SSet.Homotopy f g) (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (prism H (j+1) c) =
      endpoint f (j+1) c - endpoint g (j+1) c - prism H j (boundary j c) := by
  have comm := (transported H).comm (j+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    registeredComplex_d, registeredComplex_d] at comm
  have eqn : endpoint f (j+1) c =
      prism H j (boundary j c) + boundary (j+1) (prism H (j+1) c) + endpoint g (j+1) c := by
    have val := congrArg (fun u : (registeredComplex E).X (j+1) ⟶
          (registeredComplex E).X (j+1) => u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

end W863PrismTransport

-- W863SimplexFaces
/- Affine coordinate formulae for the registered simplexFace. The affine-barycentric
inverse used here builds on the earlier extension analysis by AscentSB in
findings/hodge/Audit.lean, commit 1e79be8f4a9373432247a69fae3748a59f9046b6. -/

namespace W863SimplexFaces

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open scoped BigOperators

theorem at_omitted {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have empty : Finset.univ.filter (fun a : Fin (j+1) => i.succAbove a = i) = ∅ := by
    ext a
    simp [Fin.succAbove_ne]
  rw [empty, Finset.sum_empty]

theorem at_retained {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) (a : Fin (j+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove a) = t.val a := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val (i.succAbove a) = _
  rw [FunOnFinite.linearMap_apply_apply]
  have one : Finset.univ.filter (fun b : Fin (j+1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b
    simp
  rw [one, Finset.sum_singleton]

/-- Face zero restores the skipped coordinate as the first affine coordinate.
Face i+1 inserts zero at the affine coordinate i. -/
noncomputable def faceAffine {j : ℕ} (i : Fin (j+2)) (u : Param j) : Param (j+1) :=
  Fin.cases (Fin.cons (1 - ∑ a, u a) u) (fun b => b.insertNth 0 u) i

theorem affine_face_zero {j : ℕ} (t : BarySimplex j) :
    affine (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t) =
      Fin.cons (1 - ∑ a, affine t a) (affine t) := by
  calc
    _ = t.val := funext fun a => at_retained (0 : Fin (j+2)) t a
    _ = _ := (congrArg Subtype.val (bary_affine t)).symm

theorem affine_face_succ {j : ℕ} (i : Fin (j+1)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) = i.insertNth 0 (affine t) := by
  apply Fin.eq_insertNth_iff.mpr
  refine ⟨at_omitted i.succ t, ?_⟩
  funext a
  change (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove a).succ = t.val a.succ
  rw [← Fin.succ_succAbove_succ]
  exact at_retained i.succ t a.succ

theorem affine_face {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succAbove t) = faceAffine i (affine t) :=
  Fin.cases (affine_face_zero t) (fun b => affine_face_succ b t) i

theorem extension_on_face {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex (j+1) E)
    (g : Param (j+1) → E) (hg : ∀ t, g (affine t) = s t)
    (i : Fin (j+2)) (t : BarySimplex j) :
    g (faceAffine i (affine t)) = simplexFace s i t := by
  rw [← affine_face]
  exact hg (_root_.stdSimplex.map i.succAbove t)

end W863SimplexFaces

-- W863Bernstein
/- Ordered-word Bernstein approximation on the registered barycentric simplex.
Using words rather than multiplicities removes multinomial coefficients from the
proof that faces commute at the very same approximation degree. -/

namespace W863Bernstein

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces
open scoped BigOperators ContDiff

noncomputable def weight {j m : ℕ} (x : BarySimplex j) (w : Fin m → Fin (j+1)) : ℝ :=
  ∏ r, x.val (w r)

theorem weight_nonneg {j m : ℕ} (x : BarySimplex j) (w : Fin m → Fin (j+1)) :
    0 ≤ weight x w := Finset.prod_nonneg fun r _ => x.property.1 (w r)

theorem sum_weight {j m : ℕ} (x : BarySimplex j) :
    (∑ w : Fin m → Fin (j+1), weight x w) = 1 := by
  change (∑ w : Fin m → Fin (j+1), ∏ r, x.val (w r)) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin (j+1)) => x.val i)]
  simp only [x.property.2, Finset.prod_const_one]

/-- Push the uniform measure on positions through the word. Degree zero has
no canonical empirical frequency and is deliberately excluded. -/
noncomputable def node {j m : ℕ} (hm : 0 < m) (w : Fin m → Fin (j+1)) : BarySimplex j := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact _root_.stdSimplex.map w (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m))

theorem node_coord {j m : ℕ} (hm : 0 < m) (w : Fin m → Fin (j+1)) (i : Fin (j+1)) :
    (node hm w).val i = (∑ r : Fin m, if w r = i then (1 : ℝ) else 0) / (m : ℝ) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  change FunOnFinite.linearMap ℝ ℝ w (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m)).val i = _
  rw [FunOnFinite.linearMap_apply_apply, div_eq_mul_inv, Finset.sum_mul]
  simp only [_root_.stdSimplex.barycenter_apply, Fintype.card_fin, Finset.sum_filter,
    ite_mul, one_mul, zero_mul]

theorem node_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1)) (w : Fin m → Fin (j+1)) :
    _root_.stdSimplex.map u (node hm w) = node hm (u ∘ w) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact _root_.stdSimplex.map_comp_apply w u (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def value {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (x : BarySimplex j) : E :=
  ∑ w : Fin m → Fin (j+1), weight x w • f (node hm w)

/-- The affine barycentric coordinate functions on the entire parameter space. -/
noncomputable def coord {j : ℕ} (i : Fin (j+1)) (u : Param j) : ℝ :=
  Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ a, u a) u i

theorem coord_affine {j : ℕ} (i : Fin (j+1)) (x : BarySimplex j) :
    coord i (affine x) = x.val i :=
  congrFun (congrArg (fun y : BarySimplex j => y.val) (bary_affine x)) i

theorem smooth_coord {j : ℕ} (i : Fin (j+1)) (r : ℕ) : ContDiff ℝ r (coord i) := by
  refine Fin.cases ?_ (fun a => ?_) i
  · change ContDiff ℝ r (fun u : Param j => 1 - ∑ a, u a)
    exact contDiff_const.sub (ContDiff.sum fun a _ => by fun_prop)
  · change ContDiff ℝ r (fun u : Param j => u a)
    fun_prop

/-- A finite vector-valued polynomial expression, globally defined on the
registered affine parameter space, even when the input is only a function. -/
noncomputable def extension {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (u : Param j) : E :=
  ∑ w : Fin m → Fin (j+1), (∏ r, coord (w r) u) • f (node hm w)

theorem extension_affine {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (x : BarySimplex j) :
    extension hm f (affine x) = value hm f x := by
  simp only [extension, value, weight, coord_affine]

theorem smooth_extension {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (r : ℕ) :
    ContDiff ℝ r (extension hm f) := by
  apply ContDiff.sum
  intro w _
  exact (contDiff_prod (fun a _ => smooth_coord (w a) r)).smul contDiff_const

noncomputable def approxSimplex {j m : ℕ} (hm : 0 < m) (s : Simplex j E) : Simplex j E :=
  ⟨value hm s, by
    have ha : Continuous (affine : BarySimplex j → Param j) :=
      continuous_pi fun a : Fin j => (continuous_apply a.succ).comp continuous_subtype_val
    have he : (fun x => extension hm (fun t => s t) (affine x)) = value hm s :=
      funext (extension_affine hm s)
    exact he ▸ (smooth_extension hm (fun t => s t) 1).continuous.comp ha⟩

theorem approxSimplex_smooth {j m : ℕ} (hm : 0 < m) (s : Simplex j E) :
    IsSmoothSimplex (approxSimplex hm s) :=
  ⟨extension hm s, smooth_extension hm s, extension_affine hm s⟩

/-- Exact naturality under the registered face, for arbitrary function values.
Words using the deleted vertex have zero weight. Every other word has a
unique lift through the increasing deletion injection. -/
theorem value_face {j m : ℕ} (hm : 0 < m) (i : Fin (j+2))
    (f : BarySimplex (j+1) → E) (x : BarySimplex j) :
    value hm f (_root_.stdSimplex.map i.succAbove x) =
      value hm (fun t => f (_root_.stdSimplex.map i.succAbove t)) x := by
  classical
  let lift : (Fin m → Fin (j+1)) → (Fin m → Fin (j+2)) := fun w => i.succAbove ∘ w
  have inj : Function.Injective lift := fun a b h => funext fun r =>
    Fin.succAbove_right_inj.mp (show i.succAbove (a r) = i.succAbove (b r) from congrFun h r)
  unfold value
  symm
  apply Finset.sum_of_injOn lift inj.injOn (fun _ _ => Finset.mem_univ _)
  · intro w _ hn
    have hit : ∃ r, w r = i := by
      by_contra! miss
      have each (r : Fin m) : ∃ a, i.succAbove a = w r := Fin.exists_succAbove_eq (miss r)
      choose a ha using each
      exact hn ⟨a, Finset.mem_univ _, funext ha⟩
    obtain ⟨r, hr⟩ := hit
    have hz : weight (_root_.stdSimplex.map i.succAbove x) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr, at_omitted])
    rw [hz, zero_smul]
  · intro w _
    have weightEq : weight (_root_.stdSimplex.map i.succAbove x) (lift w) = weight x w :=
      Finset.prod_congr rfl (fun r _ => at_retained i x (w r))
    rw [weightEq]
    exact congrArg (fun z => weight x w • f z) (node_map hm i.succAbove w)

theorem approxSimplex_face {j m : ℕ} (hm : 0 < m) (i : Fin (j+2)) (s : Simplex (j+1) E) :
    simplexFace (approxSimplex hm s) i = approxSimplex hm (simplexFace s i) := by
  apply ContinuousMap.ext
  exact fun x => value_face hm i s x

end W863Bernstein

-- W863PrismCoordinates
/- Affine coordinates and support estimates for every simplex of a prism.
Both vertex maps are arbitrary. In particular these formulas apply to the
standard degree-raising simplices in the product with the simplicial interval. -/

namespace W863PrismCoordinates

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open Set Metric
open scoped ContDiff

/-- Extend the pushforward of barycentric weights to all affine parameters. -/
noncomputable def fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (u : Param q) :
    Fin (p+1) → ℝ :=
  FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i u)

theorem fullPush_affine {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (t : BarySimplex q) :
    fullPush v (affine t) = (_root_.stdSimplex.map v t).val := by
  change FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i (affine t)) =
    FunOnFinite.linearMap ℝ ℝ v t.val
  exact congrArg (FunOnFinite.linearMap ℝ ℝ v) (funext fun i => W863Bernstein.coord_affine i t)

theorem smooth_fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (r : ℕ) :
    ContDiff ℝ r (fullPush v) := by
  let L : (Fin (q+1) → ℝ) →L[ℝ] (Fin (p+1) → ℝ) :=
    ⟨FunOnFinite.linearMap ℝ ℝ v, FunOnFinite.continuous_linearMap ℝ ℝ v⟩
  exact L.contDiff.comp (contDiff_pi.mpr fun i => W863Bernstein.smooth_coord i r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight segment from x to y at t, followed elsewhere by retraction. -/
def blend (t : ℝ) (x y : E) : E := x + t • (y - x)

theorem blend_zero (x y : E) : blend 0 x y = x := by simp [blend]
theorem blend_one (x y : E) : blend 1 x y = y := by simp [blend, add_comm x]

theorem dist_blend {t : ℝ} (ht : t ∈ Icc 0 1) (x y : E) :
    dist (blend t x y) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have eqn : blend t x y - x = t • (y-x) := by
    unfold blend
    abel
  rw [eqn, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (y-x))

/-- Evaluate the retracted linear homotopy on a barycentric simplex of the
product. The second vertex map supplies the time at every barycentric point. -/
noncomputable def simplex {p q : ℕ} (R : E → E) (hR : Continuous R) (s b : Simplex p E)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => R (blend ((_root_.stdSimplex.map time t).val 1)
    (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t))), by
    have cv := _root_.stdSimplex.continuous_map (S := ℝ) v
    have ct : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map time t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) time))
    exact hR.comp ((s.continuous.comp cv).add
      (ct.smul ((b.continuous.comp cv).sub (s.continuous.comp cv))))⟩

theorem smooth_simplex {p q : ℕ} (R : E → E) (hR : ContDiff ℝ ∞ R) (s b : Simplex p E)
    (hs : IsSmoothSimplex s) (hb : IsSmoothSimplex b)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    IsSmoothSimplex (simplex R hR.continuous s b v time) := by
  obtain ⟨g, hg, eg⟩ := hs
  obtain ⟨h, hh, eh⟩ := hb
  let pv := fun u : Param q => fun i : Fin p => fullPush v u i.succ
  let τ := fun u : Param q => fullPush (p := 1) time u 1
  have sv (r : ℕ) : ContDiff ℝ r pv := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (smooth_fullPush v r)
  have st (r : ℕ) : ContDiff ℝ r τ :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (smooth_fullPush time r)
  have ev (t : BarySimplex q) : pv (affine t) = affine (_root_.stdSimplex.map v t) :=
    funext fun i => congrFun (fullPush_affine v t) i.succ
  have et (t : BarySimplex q) : τ (affine t) = (_root_.stdSimplex.map time t).val 1 :=
    congrFun (fullPush_affine time t) 1
  refine ⟨fun u => R (blend (τ u) (g (pv u)) (h (pv u))), ?_, ?_⟩
  · intro r
    exact ((contDiff_infty.mp hR) r).comp (((hg r).comp (sv r)).add
      ((st r).smul (((hh r).comp (sv r)).sub ((hg r).comp (sv r)))))
  · intro t
    change R (blend (τ (affine t)) (g (pv (affine t))) (h (pv (affine t)))) =
      R (blend ((_root_.stdSimplex.map time t).val 1)
        (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t)))
    rw [ev, et, eg, eh]

/-- A single radius protects every interpolating prism at every dimension. -/
theorem uniform_tube {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ x ∈ X, R x = x) ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ X, ∀ y : HSpace n, dist y x < δ →
        ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X := by
  obtain ⟨R, hs, fix, U, ho, hx, into⟩ := W863ProjectiveRetraction.exists_retraction hX
  obtain ⟨δ, hp, ht⟩ := (W863ProjectiveCompact.smoothProj_compact hX).exists_thickening_subset_open ho hx
  exact ⟨R, hs, fix, δ, hp, fun x hx y hy t tmem => into (ht (Metric.mem_thickening_iff.mpr
    ⟨x, hx, (dist_blend tmem x y).trans_lt hy⟩))⟩

theorem stays_in {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ X := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩

end W863PrismCoordinates

-- W863BernsteinNatural
/- Naturality of the ordered-word Bernstein operator for every map of
vertices, including non-injective degeneracies. A coarse word has weight
equal to the sum of the weights of all its lifts. -/

namespace W863BernsteinNatural

open W863Bernstein

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- Independence of the m draws commutes with pushing each draw forward
through an arbitrary vertex map. This also handles empty fibers of u. -/
theorem weight_map {j l m : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (v : Fin m → Fin (l+1)) :
    weight (_root_.stdSimplex.map u x) v =
      ∑ w : Fin m → Fin (j+1), if u ∘ w = v then weight x w else 0 := by
  classical
  change (∏ r, (_root_.stdSimplex.map u x).val (v r)) = _
  simp only [map_coord]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases ok : u ∘ w = v
  · rw [if_pos ok]
    exact Finset.prod_congr rfl fun r _ => if_pos (congrFun ok r)
  · rw [if_neg ok]
    have miss : ∃ r, u (w r) ≠ v r := by
      by_contra! all
      exact ok (funext all)
    obtain ⟨r, hr⟩ := miss
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same degree works on every vertex map, not just a coface injection. -/
theorem value_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1))
    (f : BarySimplex l → E) (x : BarySimplex j) :
    value hm f (_root_.stdSimplex.map u x) =
      value hm (fun t => f (_root_.stdSimplex.map u t)) x := by
  classical
  calc
    _ = ∑ v : Fin m → Fin (l+1),
        (∑ w : Fin m → Fin (j+1), if u ∘ w = v then weight x w else 0) • f (node hm v) :=
      Finset.sum_congr rfl fun v _ =>
        congrArg (fun a : ℝ => a • f (node hm v)) (weight_map u x v)
    _ = ∑ v : Fin m → Fin (l+1), ∑ w : Fin m → Fin (j+1),
        if u ∘ w = v then weight x w • f (node hm v) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : u ∘ w = v
      · simp only [if_pos h]
      · simp only [if_neg h, zero_smul]
    _ = ∑ w : Fin m → Fin (j+1), weight x w • f (node hm (u ∘ w)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp
    _ = _ := Finset.sum_congr rfl fun w _ =>
      congrArg (fun y => weight x w • f y) (node_map hm u w).symm

/-- The actual bundled affine vertex map of the barycentric domains. -/
noncomputable def vertexMap {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) :
    C(BarySimplex j, BarySimplex l) :=
  ⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map u⟩

theorem approxSimplex_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1))
    (s : Simplex l E) :
    (approxSimplex hm s).comp (vertexMap u) = approxSimplex hm (s.comp (vertexMap u)) :=
  ContinuousMap.ext fun x => value_map hm u s x

end W863BernsteinNatural

-- W863NaturalCylinder
/- A natural family of simplex replacements gives a retracted simplicial cylinder,
also on degenerate singular simplices. Its standard prisms have explicit affine
coordinates, so smoothness and support can be checked separately. -/
namespace W863NaturalCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A replacement commutes with affine pushforward along every map of vertices. -/
structure Transform (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  obj {p : ℕ} : Simplex p E → Simplex p E
  map_obj {q p : ℕ} (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    (obj s).comp (vertexMap v) = obj (s.comp (vertexMap v))

noncomputable def evaluate (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  simplex R hR s (A.obj s) id time

theorem evaluate_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate A R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (A.obj s y)) := by
  change R (blend _ (s (_root_.stdSimplex.map id y)) _) = _
  rw [_root_.stdSimplex.map_id_apply]

theorem evaluate_pulled (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) time =
      simplex R hR s (A.obj s) v time := by
  apply ContinuousMap.ext
  intro y
  calc
    _ = R (blend ((_root_.stdSimplex.map time y).val 1) ((s.comp (vertexMap v)) y)
        (A.obj (s.comp (vertexMap v)) y)) := evaluate_apply ..
    _ = _ := congrArg (fun b : Simplex q E => R (blend ((_root_.stdSimplex.map time y).val 1)
      ((s.comp (vertexMap v)) y) (b y))) (A.map_obj v s).symm

theorem evaluate_map (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate A R hR s time).comp (vertexMap v) := by
  apply ContinuousMap.ext
  intro y
  change evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) y =
    evaluate A R hR s time (_root_.stdSimplex.map v y)
  rw [evaluate_apply, evaluate_apply, ← A.map_obj, _root_.stdSimplex.map_comp_apply]
  rfl

/-- The time coordinate of the cylinder comes from the second simplicial factor. -/
noncomputable def cylinder (A : Transform E) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E where
  app q := ↾fun st => (simplexEquiv q.unop.len E).symm
    (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro st
    apply (simplexEquiv V.unop.len E).injective
    change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate A R hR
      (simplexEquiv _ E ((singularSet E).map θ st.1)) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom (θ.unop.toOrderHom k)))) =
      simplexEquiv _ E ((singularSet E).map θ ((simplexEquiv _ E).symm
        (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))))
    rw [Equiv.apply_symm_apply]
    have leftMap := simplexEquiv_map (E := E) θ.unop st.1
    have rightMap := simplexEquiv_map (E := E) θ.unop
      ((simplexEquiv U.unop.len E).symm
        (evaluate A R hR (simplexEquiv U.unop.len E st.1)
          (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k)))
    let s : Simplex U.unop.len E := simplexEquiv U.unop.len E st.1
    let v : Fin (V.unop.len+1) → Fin (U.unop.len+1) := θ.unop.toOrderHom
    let τ : Fin (U.unop.len+1) → Fin 2 := (SSet.stdSimplex.objEquiv st.2).toOrderHom
    have l : evaluate A R hR (simplexEquiv V.unop.len E ((singularSet E).map θ st.1))
        (τ ∘ v) = evaluate A R hR (s.comp (vertexMap v)) (τ ∘ v) :=
      congrArg (fun b : Simplex V.unop.len E => evaluate A R hR b (τ ∘ v)) leftMap
    have r : simplexEquiv V.unop.len E ((singularSet E).map θ
        ((simplexEquiv U.unop.len E).symm (evaluate A R hR s τ))) =
        (evaluate A R hR s τ).comp (vertexMap v) :=
      rightMap.trans (congrArg (fun b : Simplex U.unop.len E => b.comp (vertexMap v))
        ((simplexEquiv U.unop.len E).apply_symm_apply (evaluate A R hR s τ)))
    exact l.trans ((evaluate_map A R hR s v τ).trans r.symm)

private theorem cylinder_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (x : SingularSimplex p E) (τ : Δ[1] _⦋p⦌) :
    simplexEquiv p E ((cylinder A R hR).app (op ⦋p⦌) (x, τ)) =
      evaluate A R hR (simplexEquiv p E x) (fun k => τ k) :=
  (simplexEquiv p E).apply_symm_apply _

noncomputable def homotopy (A : Transform E) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder A R hR) (SSet.ι₁ ≫ cylinder A R hR) where
  h := cylinder A R hR
  h₀ := rfl
  h₁ := rfl
  rel := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.2

noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1 k

noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2 k

/-- The signed sum uses exactly these standard affine simplices. -/
theorem piece_eq (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy A R hR) i s =
      simplex R hR s (A.obj s) (spatial i) (temporal i) := by
  let α := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1
  let τ := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2
  change simplexEquiv (p+1) E ((cylinder A R hR).app _
    ((SSet.yonedaEquiv.symm ((simplexEquiv p E).symm s)).app _ α, τ)) = _
  rw [cylinder_apply, ← SSet.stdSimplex.map_objEquiv_op_apply, simplexEquiv_map,
    Equiv.apply_symm_apply]
  exact evaluate_pulled A R hR s (spatial i) (temporal i)

private theorem constant_mass {q : ℕ} (a : Fin 2) (y : BarySimplex q) :
    (_root_.stdSimplex.map (fun _ : Fin (q+1) => a) y).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a = 1 <;> simp [h, y.property.2]

theorem zero_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₀ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₀_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (0 : Fin 2) :=
    funext (SSet.ι₀_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (0 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [hn, if_false, blend_zero, ContinuousMap.comp_apply]

theorem one_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (A.obj s) := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₁ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₁_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (1 : Fin 2) :=
    funext (SSet.ι₁_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (1 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  change R (blend 1 (s t) (A.obj s t)) = R (A.obj s t)
  exact congrArg R (blend_one (s t) (A.obj s t))

end W863NaturalCylinder

-- W863RipsRealization
/- A finite flag complex of centers, with its barycentric carrier inside a
standard simplex. Its defining radius is strict at vertices; the carrier
is nevertheless closed because it is a finite union of closed faces. -/

namespace W863RipsRealization

open scoped BigOperators
open Set OMA.S_wp_hodge_conjecture W863PrismCoordinates

variable {ι : Type*} [Fintype ι]

abbrev Point (ι : Type*) [Fintype ι] := ↥(_root_.stdSimplex ℝ ι)

section Faces

variable {E : Type*} [PseudoMetricSpace E]

def Carrier (c : ι → E) (δ : ℝ) : Set (Point ι) :=
  {t | ∀ i j, 0 < t.val i → 0 < t.val j → dist (c i) (c j) < δ}

def face (F : Finset ι) : Set (Point ι) :=
  {t | ∀ i, i ∉ F → t.val i = 0}

omit [Fintype ι] in
/-- Nonempty cliques, including all singletons, form an actual finite-vertex
abstract simplicial complex when the radius is positive. -/
def complex (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : AbstractSimplicialComplex ι where
  faces := {F | F.Nonempty ∧ ∀ i ∈ F, ∀ j ∈ F, dist (c i) (c j) < δ}
  isRelLowerSet_faces := fun {_} hF =>
    ⟨hF.1, fun _ sub hn => ⟨hn, fun i hi j hj => hF.2 i (sub hi) j (sub hj)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    intro i hi j hj
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj, dist_self]
    exact hδ

theorem positive_coordinate (t : Point ι) : ∃ i, 0 < t.val i := by
  by_contra! nonpos
  have zero : (∑ i, t.val i) = 0 :=
    Finset.sum_eq_zero fun i _ => (nonpos i).antisymm (t.property.1 i)
  rw [t.property.2] at zero
  exact one_ne_zero zero

theorem mem_carrier_iff_face (c : ι → E) {δ : ℝ} (hδ : 0 < δ) (t : Point ι) :
    t ∈ Carrier c δ ↔ ∃ F ∈ (complex c hδ).faces, t ∈ face F := by
  classical
  constructor
  · intro ht
    let F := Finset.univ.filter (fun i => 0 < t.val i)
    have memF (i : ι) : i ∈ F ↔ 0 < t.val i := by simp [F]
    obtain ⟨i, hi⟩ := positive_coordinate t
    refine ⟨F, ⟨⟨i, (memF i).mpr hi⟩, fun a ha b hb => ht _ _ ((memF _).mp ha) ((memF _).mp hb)⟩, ?_⟩
    intro a ha
    exact (le_of_not_gt (fun hp => ha ((memF a).mpr hp))).antisymm (t.property.1 a)
  · rintro ⟨F, hF, ht⟩ i j hi hj
    have contained (a : ι) (ha : 0 < t.val a) : a ∈ F := by
      by_contra hn
      exact ha.ne' (ht a hn)
    exact hF.2 i (contained i hi) j (contained j hj)

theorem carrier_eq (c : ι → E) {δ : ℝ} (hδ : 0 < δ) :
    Carrier c δ = ⋃ F : ↥(complex c hδ).faces, face F.val := by
  ext t
  rw [mem_carrier_iff_face c hδ, Set.mem_iUnion]
  constructor
  · rintro ⟨F, hF, ht⟩
    exact ⟨⟨F, hF⟩, ht⟩
  · rintro ⟨⟨F, hF⟩, ht⟩
    exact ⟨F, hF, ht⟩

theorem face_closed (F : Finset ι) : IsClosed (face F) := by
  classical
  have eqn : face F = ⋂ i : {i : ι // i ∉ F}, {t : Point ι | t.val i.val = 0} := by
    ext t
    change (∀ i, i ∉ F → t.val i = 0) ↔ _
    rw [Set.mem_iInter]
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩
  rw [eqn]
  exact isClosed_iInter fun i =>
    isClosed_eq ((continuous_apply i.val).comp continuous_subtype_val) continuous_const

theorem carrier_closed (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : IsClosed (Carrier c δ) := by
  classical
  rw [carrier_eq c hδ]
  exact isClosed_iUnion_of_finite fun F => face_closed F.val

theorem carrier_compact (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : IsCompact (Carrier c δ) :=
  (carrier_closed c hδ).isCompact

end Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def barycenter (c : ι → E) (t : Point ι) : E := ∑ i, t.val i • c i

theorem continuous_barycenter (c : ι → E) : Continuous (barycenter c) := by
  unfold barycenter
  exact continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- Only positive coordinates constrain the centers. At least one coordinate
is positive, which makes the distance estimate strict. -/
theorem dist_barycenter_lt (c : ι → E) (t : Point ι) (x : E) {δ : ℝ}
    (near : ∀ i, 0 < t.val i → dist (c i) x < δ) :
    dist (barycenter c t) x < δ := by
  have diff : (∑ i, t.val i • (c i - x)) = barycenter c t - x := by
    simp only [barycenter, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      t.property.2, one_smul]
  have leterm (i : ι) : t.val i * dist (c i) x ≤ t.val i * δ := by
    by_cases hi : 0 < t.val i
    · exact mul_le_mul_of_nonneg_left (near i hi).le hi.le
    · rw [(le_of_not_gt hi).antisymm (t.property.1 i), zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := positive_coordinate t
  calc
    dist (barycenter c t) x = ‖∑ i, t.val i • (c i - x)‖ := by rw [dist_eq_norm, diff]
    _ ≤ ∑ i, ‖t.val i • (c i - x)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (c i) x := Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i), dist_eq_norm]
    _ < ∑ i, t.val i * δ := Finset.sum_lt_sum (fun i _ => leterm i)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (near j hj) hj⟩
    _ = δ := by rw [← Finset.sum_mul, t.property.2, one_mul]

/-- Retraction of the abstract carrier's barycentric realization into X. -/
noncomputable def realize {X : Set E} (c : ι → E) (inX : ∀ i, c i ∈ X)
    {δ : ℝ} (R : C(E,E))
    (near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X) :
    C(↥(Carrier c δ), X) := by
  let f : ↥(Carrier c δ) → E := fun t => R (barycenter c t.val)
  have hf : Continuous f :=
    R.continuous.comp ((continuous_barycenter c).comp continuous_subtype_val)
  have mem (t : ↥(Carrier c δ)) : f t ∈ X := by
    obtain ⟨j, hj⟩ := positive_coordinate t.val
    exact near (c j) (inX j) _ (dist_barycenter_lt c t.val (c j) fun i hi =>
      t.property i j hi hj)
  exact ⟨fun t => ⟨f t, mem t⟩, hf.subtype_mk mem⟩

theorem realize_apply {X : Set E} (c : ι → E) (inX : ∀ i, c i ∈ X)
    {δ : ℝ} (R : C(E,E)) (near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X)
    (t : Carrier c δ) : (realize c inX R near t).val = R (barycenter c t.val) := rfl

end W863RipsRealization

-- W863VertexRounding
/- Rounding the vertices of a sufficiently small simplex produces one of a
finite list of affine simplices. The selection of a center at a vertex may be
discontinuous; interpolation has continuous barycentric coefficients. -/

namespace W863VertexRounding

open OMA.S_wp_hodge_conjecture W863BernsteinNatural W863RipsRealization
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

noncomputable def affineSimplex {j : ℕ} (a : Fin (j+1) → E) : Simplex j E :=
  ⟨barycenter a, continuous_barycenter a⟩

theorem affine_map {p q : ℕ} (a : Fin (p+1) → E) (v : Fin (q+1) → Fin (p+1)) :
    (affineSimplex a).comp (vertexMap v) = affineSimplex (a ∘ v) := by
  classical
  apply ContinuousMap.ext
  intro x
  change (∑ i, ((_root_.stdSimplex.map v x).val i) • a i) = ∑ k, x.val k • a (v k)
  simp only [map_coord, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

noncomputable def labels {j : ℕ} (Q : E → ι) (s : Simplex j E) (i : Fin (j+1)) : ι :=
  Q (s (_root_.stdSimplex.vertex i))

omit [NormedSpace ℝ E] in
theorem labels_map {p q : ℕ} (Q : E → ι) (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    labels Q (s.comp (vertexMap v)) = labels Q s ∘ v := by
  funext i
  change Q (s (_root_.stdSimplex.map v (_root_.stdSimplex.vertex i))) = Q (s (_root_.stdSimplex.vertex (v i)))
  rw [_root_.stdSimplex.map_vertex]

noncomputable def transform (c : ι → E) (Q : E → ι) : W863NaturalCylinder.Transform E where
  obj s := affineSimplex (c ∘ labels Q s)
  map_obj v s := by
    rw [affine_map, labels_map, Function.comp_assoc]

theorem close {j : ℕ} (c : ι → E) (Q : E → ι) {X : Set E} {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (s : Simplex j E) (inside : ∀ x, s x ∈ X)
    (small : ∀ x y, dist (s x) (s y) < δ / 2) (x : BarySimplex j) :
    dist ((transform c Q).obj s x) (s x) < δ := by
  change dist (barycenter (c ∘ labels Q s) x) (s x) < δ
  refine dist_barycenter_lt (c ∘ labels Q s) x (s x) ?_
  intro i _
  let v : BarySimplex j := _root_.stdSimplex.vertex i
  calc
    dist (c (Q (s v))) (s x) ≤ dist (c (Q (s v))) (s v) + dist (s v) (s x) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (near _ (inside v)) (small v x)
    _ = δ := add_halves _

variable [Fintype ι]

/-- The family is fixed in degree j and independent of the input chain. -/
noncomputable def templates (j : ℕ) (c : ι → E) (R : C(E,E)) : Finset (Simplex j E) := by
  classical
  exact (Finset.univ : Finset (Fin (j+1) → ι)).image (fun v => R.comp (affineSimplex (c ∘ v)))

theorem mem_templates {j : ℕ} (c : ι → E) (Q : E → ι) (R : C(E,E)) (s : Simplex j E) :
    R.comp ((transform c Q).obj s) ∈ templates j c R := by
  classical
  exact Finset.mem_image.mpr ⟨labels Q s, Finset.mem_univ _, rfl⟩

theorem card_templates (j : ℕ) (c : ι → E) (R : C(E,E)) :
    (templates j c R).card ≤ (Fintype.card ι) ^ (j+1) := by
  classical
  simpa only [templates, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (j+1) → ι)))
      (f := fun v => R.comp (affineSimplex (c ∘ v))))

end W863VertexRounding

-- W863SupportClasses
/- Supported representatives for the chain model in the registered Hodge statement. -/

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker

/-- Cycles with representatives supported on `Y` before forming the quotient. -/
noncomputable def supportedCycles (j : ℕ) (Y : Set E) : Submodule ℚ (Chain j E) :=
  supportedChains j Y ⊓ cycles E j

theorem mem_supportedCycles {j : ℕ} (Y : Set E) (c : Chain j E) :
    c ∈ supportedCycles j Y ↔ ChainIn Y c ∧ IsCycle c := by
  rw [supportedCycles, Submodule.mem_inf, mem_supportedChains, mem_cycles]

/-- Boundaries of rational chains supported on `X`. -/
noncomputable def supportedBoundaries (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  (supportedChains (j + 1) X).map (boundary j)

theorem mem_supportedBoundaries {j : ℕ} (X : Set E) (d : Chain j E) :
    d ∈ supportedBoundaries j X ↔
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = d := by
  simp only [supportedBoundaries, Submodule.mem_map, mem_supportedChains]

/-- Classes admitting a cycle on `Y`, with equivalence measured by boundaries in `X`. -/
noncomputable def supportImage (j : ℕ) (X Y : Set E) :
    Submodule ℚ (Chain j E ⧸ supportedBoundaries j X) :=
  (supportedCycles j Y).map (supportedBoundaries j X).mkQ

theorem representative_iff {j : ℕ} (X Y : Set E) (c : Chain j E) :
    (∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = c - a) ↔
      (supportedBoundaries j X).mkQ c ∈ supportImage j X Y := by
  change _ ↔ (supportedBoundaries j X).mkQ c ∈
    (supportedCycles j Y).map (supportedBoundaries j X).mkQ
  constructor
  · rintro ⟨a, haY, haCycle, b, hbX, hba⟩
    have hdiff : c - a ∈ supportedBoundaries j X :=
      (mem_supportedBoundaries X (c - a)).mpr ⟨b, hbX, hba⟩
    exact Submodule.mem_map.mpr
      ⟨a, (mem_supportedCycles Y a).mpr ⟨haY, haCycle⟩,
        ((Submodule.Quotient.eq (supportedBoundaries j X)).mpr hdiff).symm⟩
  · intro h
    obtain ⟨a, ha, hclass⟩ := Submodule.mem_map.mp h
    obtain ⟨haY, haCycle⟩ := (mem_supportedCycles Y a).mp ha
    have hdiff : c - a ∈ supportedBoundaries j X :=
      (Submodule.Quotient.eq (supportedBoundaries j X)).mp hclass.symm
    exact ⟨a, haY, haCycle, (mem_supportedBoundaries X (c - a)).mp hdiff⟩

/-- The class criterion for the geometric conclusion of the registered conjecture. -/
theorem target_conclusion_iff {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) :
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      (supportedBoundaries (2 * k) X).mkQ c ∈ supportImage (2 * k) X Y := by
  constructor
  · rintro ⟨Y, hYX, hSmall, h⟩
    exact ⟨Y, hYX, hSmall, (representative_iff X Y c).mp h⟩
  · rintro ⟨Y, hYX, hSmall, h⟩
    exact ⟨Y, hYX, hSmall, (representative_iff X Y c).mpr h⟩

end W863SupportClasses

-- W863OrdinaryPrismSupport
/- Support and boundary of the simplicial prism on ordinary rational chains. -/

namespace W863PrismSupport

open OMA.S_wp_hodge_conjecture W863SingularSimplex W863PrismTransport
open W863SupportClasses
open CategoryTheory
open scoped BigOperators

section Linear
variable {E V : Type*} [TopologicalSpace E] [AddCommGroup V] [Module ℚ V]

theorem sum_on_support {j : ℕ} (L : Chain j E →ₗ[ℚ] V) (c : Chain j E) :
    L c = ∑ s ∈ c.support, L (Finsupp.single s (c s)) := by
  classical
  rw [← map_sum]
  exact congrArg L (Finsupp.sum_single c).symm

theorem agree_on_support {j : ℕ} (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (agree : ∀ s ∈ c.support, L (Finsupp.single s (c s)) = M (Finsupp.single s (c s))) :
    L c = M c := by
  rw [sum_on_support L c, sum_on_support M c]
  exact Finset.sum_congr rfl agree

end Linear

variable {E : Type} [TopologicalSpace E] {f g : singularSet E ⟶ singularSet E}

theorem prism_mem (H : SSet.Homotopy f g) {j : ℕ} (V : Submodule ℚ (Chain (j+1) E))
    (c : Chain j E)
    (h : ∀ s ∈ c.support, ∀ i : Fin (j+1), Finsupp.single (piece H i s) (c s) ∈ V) :
    prism H j c ∈ V := by
  classical
  rw [sum_on_support (prism H j) c]
  apply V.sum_mem
  intro s hs
  rw [prism_single]
  exact V.neg_mem (V.sum_mem fun i _ => V.toAddSubgroup.zsmul_mem (h s hs i) _)

theorem inside_prism (H : SSet.Homotopy f g) {j : ℕ} (X : Set E) (c : Chain j E)
    (inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X) :
    ChainIn X (prism H j c) := by
  apply (mem_supportedChains X _).mp
  exact prism_mem H _ c (fun s hs i => Finsupp.single_mem_supported ℚ _ (inside s hs i))

theorem boundary_on_cycle (H : SSet.Homotopy f g) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (prism H j c) = endpoint f j c - endpoint g j c := by
  cases j with
  | zero => exact boundary_zero H c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_succ, hc, map_zero, sub_zero]

end W863PrismSupport

-- W863OrdinaryRounding
/- Vertex rounding and its explicit supported filling for ordinary rational chains. -/

namespace W863SmallRepresentatives

open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem cycle_of_boundary_sub {c a : Chain j E} (hz : IsCycle c) (P : Chain (j+1) E)
    (hp : boundary j P = c - a) : IsCycle a := by
  have origin := (W863SupportClasses.mem_cycles c).mpr hz
  have boundary_mem := (W863SupportClasses.mem_cycles (boundary j P)).mpr (isCycle_boundary j P)
  apply (W863SupportClasses.mem_cycles a).mp
  have h := (W863SupportClasses.cycles E j).sub_mem origin boundary_mem
  have back : c - (c - a) = a := by abel
  rwa [hp, back] at h

noncomputable def rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E)) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => R.comp ((transform c Q).obj s))

theorem rounded_single {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (s : Simplex j E) (v : ℚ) : rounded c Q R j (Finsupp.single s v) =
      Finsupp.single (R.comp ((transform c Q).obj s)) v := Finsupp.mapDomain_single

theorem rounded_preimage {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain j E) (s : Simplex j E) (hs : s ∈ (rounded c Q R j a).support) :
    ∃ t ∈ a.support, R.comp ((transform c Q).obj t) = s := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j E => R.comp ((transform c Q).obj t))
      (s := a) hs)

/-- The explicit vertex-rounded chain comes with a filling in X. Tracking
the rounded chain identifies the actual words surviving cancellation. -/
theorem rounded_filling {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    ChainIn X (rounded c Q R j a) ∧ IsCycle (rounded c Q R j a) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = a - rounded c Q R j a := by
  classical
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have boundary_eq : boundary j (prism H j a) = a - z :=
    (boundary_on_cycle H a hz).trans (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  have cy := cycle_of_boundary_sub hz _ boundary_eq
  exact ⟨inside, cy, prism H j a, in_prism, boundary_eq⟩

end W863SmallRepresentatives

-- W863SubdivisionMesh
/- Mesh loss for a simplex of barycenters of nested faces. All sets index
vertex positions; the vertex map itself need not be injective. -/

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_map {j p q : ℕ} (f : Fin (p+1) → Fin (q+1)) (v : Fin (j+1) → BarySimplex p) :
    _root_.stdSimplex.map f (center j v) = center j (fun i => _root_.stdSimplex.map f (v i)) :=
  W863AffineWords.map_mean f v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision

-- W863NearestRepresentatives
/- Representative simplices characterized by polynomial minimization.
One finite set of centers and one real polynomial system work in every
degree. Only words surviving subdivision and vertex rounding are used:
every query on each such affine word lies in the uniqueness tube. -/
namespace W863NearestRepresentatives

open OMA.S_wp_hodge_conjecture W863ClosestTube W863ProjectiveEuclidean W863ProjectiveNearest
open W863FiniteNet W863VertexRounding W863SmallRepresentatives W863PrismCoordinates
open W863RegisteredSubdivision W863SupportClasses

variable {n d : ℕ} {X : Set (HSpace n)}

/-- Over every point of the simplex the value is the unique minimizing
solution of the same finite matrix equations for an affine query. -/
def IsNearestWord {j : ℕ} (P : Finset (MvPolynomial (Index n) ℝ))
    (vertices : Fin (j+1) → HSpace n) (s : Simplex j (HSpace n)) : Prop :=
  ∀ t B, B = s t ↔ B ∈ equationLocus P ∧ ∀ C ∈ equationLocus P,
    squaredDistance (affineSimplex vertices t) B ≤ squaredDistance (affineSimplex vertices t) C

/-- Pairwise Euclidean control of the unique nearest values by their affine queries. -/
def TwoPointControl {j : ℕ} (v : Fin (j+1) → HSpace n)
    (s : Simplex j (HSpace n)) : Prop :=
  ∀ t u, dist (e n (s t)) (e n (s u)) ≤
    2 * dist (e n (affineSimplex v t)) (e n (affineSimplex v u))

theorem finite_words_controlled (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ centers : Finset (HSpace n),
      X = equationLocus P ∧ (centers : Set (HSpace n)) ⊆ X ∧
      ∀ j (c : Chain j (HSpace n)), ChainIn X c → IsCycle c →
        ∃ z : Chain j (HSpace n), ChainIn X z ∧ IsCycle z ∧
          (∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-z) ∧
          ∀ s ∈ z.support, ∃ v : Fin (j+1) → ↥centers,
            IsNearestWord P (fun i => (v i).val) s ∧ TwoPointControl (fun i => (v i).val) s := by
  classical
  obtain ⟨P,R,δ,hδ,locus,fixed,minimizes,lip⟩ := W863ClosestTube.exists_retraction_controlled hX
  obtain ⟨net⟩ := exists_net (W863ProjectiveCompact.smoothProj_compact hX) hδ
  obtain ⟨Q,near⟩ := W863FiniteNet.quantizer net hX.2.1.nonempty
  let center : ↥net.centers → HSpace n := fun v => v.val
  have tube (x : HSpace n) (hx : x ∈ X) (y : HSpace n) (hy : dist y x < δ)
      (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : R (blend t x y) ∈ X :=
    (minimizes x hx _ ((dist_blend ht x y).trans_lt hy)).1
  refine ⟨P,net.centers,locus,net.inside,?_⟩
  intro j c hc hz
  obtain ⟨N,hN⟩ := W863SmallChains.eventually_diameter c (half_pos hδ)
  let a := ((subdivision j)^[N]) c
  obtain ⟨ha, hza, b, hb, eqb⟩ := iterate_representative N c hc hz
  have small := hN N le_rfl
  let z := rounded center Q R j a
  obtain ⟨hzX,hzc,b',hb',eqb'⟩ := rounded_filling center Q R fixed near tube a ha hza small
  refine ⟨z,hzX,hzc,⟨b+b',?_,?_⟩,?_⟩
  · exact (mem_supportedChains X _).mp ((supportedChains (j+1) X).add_mem
      ((mem_supportedChains X _).mpr hb) ((mem_supportedChains X _).mpr hb'))
  · change boundary j b = c-a at eqb
    change boundary j b' = a-z at eqb'
    rw [map_add, eqb, eqb']
    abel
  · intro s hs
    obtain ⟨v,hv,rfl⟩ := rounded_preimage center Q R a s hs
    have inside : ∀ x, v x ∈ X := ha v (Finsupp.mem_support_iff.mp hv)
    have protectedQuery := close center Q near v inside (small v hv)
    refine ⟨labels Q v, ?_, ?_⟩
    · intro t B
      exact (minimizes (v t) (inside t) ((transform center Q).obj v t) (protectedQuery t)).2 B
    · intro t u
      exact lip ((transform center Q).obj v t) ((transform center Q).obj v u)
        ⟨v t, inside t, protectedQuery t⟩ ⟨v u, inside u, protectedQuery u⟩

theorem finite_words (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ centers : Finset (HSpace n),
      X = equationLocus P ∧ (centers : Set (HSpace n)) ⊆ X ∧
      ∀ j (c : Chain j (HSpace n)), ChainIn X c → IsCycle c →
        ∃ z : Chain j (HSpace n), ChainIn X z ∧ IsCycle z ∧
          (∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-z) ∧
          ∀ s ∈ z.support, ∃ v : Fin (j+1) → ↥centers, IsNearestWord P (fun i => (v i).val) s := by
  obtain ⟨P, centers, locus, inside, representatives⟩ := finite_words_controlled hX
  refine ⟨P, centers, locus, inside, ?_⟩
  intro j c hc hz
  obtain ⟨z, hXz, cycle, filling, words⟩ := representatives j c hc hz
  refine ⟨z, hXz, cycle, filling, ?_⟩
  intro s hs
  obtain ⟨v, word, _⟩ := words s hs
  exact ⟨v, word⟩

theorem unique_word {j : ℕ} {P : Finset (MvPolynomial (Index n) ℝ)}
    {v : Fin (j+1) → HSpace n} {s t : Simplex j (HSpace n)}
    (hs : IsNearestWord P v s) (ht : IsNearestWord P v t) : s = t := by
  apply ContinuousMap.ext
  intro x
  exact (ht x (s x)).mpr ((hs x (s x)).mp rfl)

/-- A complex algebraic support bound for each minimizing word gives one
support for all cycles in the same degree, chosen before the input cycle.
The hypothesis concerns scalar-parameterized simplices and ordinary
algebraic dimension. No chain or homology occurs in that hypothesis. -/
theorem uniform_support_of_controlled_word_bounds (hX : SmoothProj n d X) (j : ℕ)
    (cover : ∀ (P : Finset (MvPolynomial (Index n) ℝ)), X = equationLocus P →
      ∀ (v : Fin (j+1) → HSpace n), (∀ i, v i ∈ X) → ∀ s : Simplex j (HSpace n),
        IsNearestWord P v s → TwoPointControl v s → ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range s ⊆ Y) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
      ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
        ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-a := by
  classical
  obtain ⟨P,centers,locus,inside,reps⟩ := finite_words_controlled hX
  let V := Fin (j+1) → ↥centers
  let points (v : V) : Fin (j+1) → HSpace n := fun i => (v i).val
  let T := (Finset.univ : Finset V).filter fun v =>
    ∃ s, IsNearestWord P (points v) s ∧ TwoPointControl (points v) s
  have realize (w : ↥T) : ∃ s, IsNearestWord P (points w.val) s ∧ TwoPointControl (points w.val) s :=
    (Finset.mem_filter.mp w.property).2
  let simplex (w : ↥T) := Classical.choose (realize w)
  have realizes (w : ↥T) : IsNearestWord P (points w.val) (simplex w) ∧
      TwoPointControl (points w.val) (simplex w) := Classical.choose_spec (realize w)
  have one (w : ↥T) := cover P locus (points w.val)
    (fun i => inside (w.val i).property) (simplex w) (realizes w).1 (realizes w).2
  choose Y contained bounded carries using one
  let Z := ⋃ w ∈ (Finset.univ : Finset ↥T), Y w
  refine ⟨Z, ?_, W863CertifiedSupports.smallSupport_finset Finset.univ Y (fun w _ => bounded w), ?_⟩
  · intro x hx
    obtain ⟨w,_,hw⟩ := Set.mem_iUnion₂.mp hx
    exact contained w hw
  · intro c hc hz
    obtain ⟨z,_,cycle,fills,words⟩ := reps j c hc hz
    refine ⟨z,?_,cycle,fills⟩
    intro s hs x
    obtain ⟨v,word,control⟩ := words s (Finsupp.mem_support_iff.mpr hs)
    let w : ↥T := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,word,control⟩⟩
    have same : s = simplex w := unique_word word (realizes w).1
    exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_univ _, carries w
      (Set.mem_range.mpr ⟨x, congrArg (fun t : Simplex j (HSpace n) => t x) same.symm⟩)⟩

theorem uniform_support_of_word_bounds (hX : SmoothProj n d X) (j : ℕ)
    (cover : ∀ (P : Finset (MvPolynomial (Index n) ℝ)), X = equationLocus P →
      ∀ (v : Fin (j+1) → HSpace n), (∀ i, v i ∈ X) → ∀ s : Simplex j (HSpace n),
        IsNearestWord P v s → ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range s ⊆ Y) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
      ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
        ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-a := by
  apply uniform_support_of_controlled_word_bounds hX j
  exact fun P locus v inside s word _ => cover P locus v inside s word

end W863NearestRepresentatives

-- W863NearestCoordinateFormula
/- # Finite polynomial sign descriptions for the real nearest-point conditions -/

namespace W863NearestCoordinateFormula

open OMA.S_wp_hodge_conjecture W863RealEquations W863ProjectiveEuclidean
open MvPolynomial W863PolynomialPullback W863PolynomialClosure

variable {σ : Type*} {n j m : ℕ}

def locus (P : Finset (MvPolynomial (Index n) ℝ)) (b : Index n → ℝ) : Prop :=
  ∀ f ∈ P, eval b f = 0

noncomputable def query (v : Fin (j+1) → HSpace n) (t : Fin (j+1) → ℝ) (i : Index n) :
    ℝ := ∑ h, t h * realCoordinates (v h) i

noncomputable def distance (u b : Index n → ℝ) : ℝ := ∑ i, (u i - b i)^2

def minimum (P : Finset (MvPolynomial (Index n) ℝ)) (u b : Index n → ℝ) : Prop :=
  ∀ c : Index n → ℝ, locus P c → distance u b ≤ distance u c

def columnIndex (p : Fin (n+1)) (a : Bool × Fin (n+1)) : Index n := (a.1, a.2, p)

def feasible (P : Finset (MvPolynomial (Index n) ℝ)) (v : Fin (j+1) → HSpace n)
    (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1)) (x : Fin m → ℝ)
    (t : Fin (j+1) → ℝ) (b : Index n → ℝ) (l : ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧ locus P b ∧ minimum P (query v t) b ∧
    ∀ i, x i = l * b (columnIndex p (a i))

theorem locus_presented (P : Finset (MvPolynomial (Index n) ℝ))
    (b : Index n → MvPolynomial σ ℝ) :
    Presented (fun x => locus P (fun i => eval x (b i))) := by
  have one (f : MvPolynomial (Index n) ℝ) :
      Presented (fun z => eval z f = 0) :=
    (equal f 0).congr fun z => by rw [map_zero]
  exact preimage (all_finset P (fun f z => eval z f = 0) (fun f _ => one f)) b

private noncomputable def squared (u b : Index n → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ := ∑ i, (u i - b i)^2

private theorem eval_squared (u b : Index n → MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval x (squared u b) = distance (fun i => eval x (u i)) (fun i => eval x (b i)) := by
  simp only [squared, distance, map_sum, map_pow, map_sub]

theorem minimum_presented (P : Finset (MvPolynomial (Index n) ℝ))
    (u b : Index n → MvPolynomial σ ℝ) :
    Presented (fun x => minimum P (fun i => eval x (u i)) (fun i => eval x (b i))) := by
  let extend (f : MvPolynomial σ ℝ) : MvPolynomial (σ ⊕ Index n) ℝ := rename Sum.inl f
  let c : Index n → MvPolynomial (σ ⊕ Index n) ℝ := fun i => X (.inr i)
  have ineq := W863PolynomialClosure.le (squared (extend ∘ u) (extend ∘ b))
    (squared (extend ∘ u) c)
  apply (forall_finiteCoordinates ((locus_presented P c).imp ineq)).congr
  intro x
  unfold minimum
  apply forall_congr'
  intro z
  simp only [eval_squared, extend, c, eval_rename, eval_X, Sum.elim_inr,
    Function.comp_def, Sum.elim_inl]

theorem feasible_presented (P : Finset (MvPolynomial (Index n) ℝ))
    (v : Fin (j+1) → HSpace n) (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1))
    (x : Fin m → MvPolynomial σ ℝ) (t : Fin (j+1) → MvPolynomial σ ℝ)
    (b : Index n → MvPolynomial σ ℝ) (l : MvPolynomial σ ℝ) :
    Presented (fun z => feasible P v p a (fun i => eval z (x i))
      (fun i => eval z (t i)) (fun i => eval z (b i)) (eval z l)) := by
  let u (h : Index n) : MvPolynomial σ ℝ := ∑ i, t i * C (realCoordinates (v i) h)
  have q (z : σ → ℝ) (h : Index n) : eval z (u h) = query v (fun i => eval z (t i)) h := by
    simp only [u, query, map_sum, map_mul, eval_C]
  have positive := all_finite _ (fun i => W863PolynomialClosure.le (0 : MvPolynomial σ ℝ) (t i))
  have total := equal (∑ i, t i) (1 : MvPolynomial σ ℝ)
  have scaled := all_finite _ (fun i => equal (x i) (l * b (columnIndex p (a i))))
  apply (conjunction positive (conjunction total (conjunction (locus_presented P b)
    (conjunction (minimum_presented P u b) scaled)))).congr
  intro z
  simp only [feasible, map_zero, map_sum, map_one, map_mul, q]

end W863NearestCoordinateFormula

-- W863NearestWordImage
/- # Scaled pivot-column images of polynomial nearest words

Real matrix coordinates range over all complex matrices. A universal real
coordinate block therefore tests every competitor in the nearest-word formula. -/

namespace W863NearestWordImage

open OMA.S_wp_hodge_conjecture W863RealEquations W863ProjectiveEuclidean
open W863PlanePresentation W863VertexRounding W863RealConeParameters
open W863NearestRepresentatives W863NearestCoordinateFormula
open W863PolynomialPullback W863PolynomialClosure MvPolynomial

variable {n j m : ℕ}

private def matrix (b : Index n → ℝ) : HSpace n := fun i => ⟨b (false,i), b (true,i)⟩

private theorem coordinates_matrix (b : Index n → ℝ) : realCoordinates (matrix b) = b := by
  funext i
  rcases i with ⟨flag,i⟩
  cases flag <;> rfl

private theorem matrix_coordinates (B : HSpace n) : matrix (realCoordinates B) = B := by
  funext i
  exact Complex.ext rfl rfl

private theorem affine_coordinates (v : Fin (j+1) → HSpace n) (t : BarySimplex j) :
    realCoordinates (affineSimplex v t) = query v t.val := by
  funext i
  let L : HSpace n →ₗ[ℝ] ℝ :=
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Index n => ℝ) i).comp (e n).toContinuousLinearMap.toLinearMap
  change L (∑ h, t.val h • v h) = ∑ h, t.val h * L (v h)
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem column_coordinate (B : HSpace n) (p : Fin (n+1)) (a : Bool × Fin (n+1)) :
    realCoordinates (column B p) a = realCoordinates B (columnIndex p a) := by
  obtain ⟨flag,i⟩ := a
  cases flag <;> rfl

private theorem distance_coordinates (v : Fin (j+1) → HSpace n) (t : BarySimplex j)
    (B : HSpace n) :
    W863ProjectiveNearest.squaredDistance (affineSimplex v t) B =
      distance (query v t.val) (realCoordinates B) := by
  unfold W863ProjectiveNearest.squaredDistance distance
  rw [affine_coordinates]

private theorem nearest_coordinates {P : Finset (MvPolynomial (Index n) ℝ)}
    {v : Fin (j+1) → HSpace n} {s : Simplex j (HSpace n)} (hs : IsNearestWord P v s)
    (t : BarySimplex j) (b : Index n → ℝ) :
    locus P b ∧ minimum P (query v t.val) b ↔ matrix b = s t := by
  rw [hs t (matrix b)]
  constructor
  · rintro ⟨hb, hmin⟩
    refine ⟨?_, fun C hC => ?_⟩
    · change locus P (realCoordinates (matrix b))
      rwa [coordinates_matrix]
    · rw [distance_coordinates, distance_coordinates, coordinates_matrix]
      exact hmin (realCoordinates C) hC
  · rintro ⟨hb, hmin⟩
    refine ⟨?_, fun c hc => ?_⟩
    · change locus P (realCoordinates (matrix b)) at hb
      rwa [coordinates_matrix] at hb
    · have mem : matrix c ∈ W863ClosestTube.equationLocus P := by
        change locus P (realCoordinates (matrix c))
        rwa [coordinates_matrix]
      have bound := hmin (matrix c) mem
      simpa only [distance_coordinates, coordinates_matrix] using bound

private abbrev Witness (n j : ℕ) := Fin (j+1) ⊕ (Index n ⊕ Unit)

theorem tupleImage_presented {P : Finset (MvPolynomial (Index n) ℝ)}
    {v : Fin (j+1) → HSpace n} {s : Simplex j (HSpace n)} (hs : IsNearestWord P v s)
    (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1)) :
    Presented (fun x => x ∈ tupleImage (fun t : BarySimplex j => column (s t) p) a) := by
  let xvar (i : Fin m) : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inl i)
  let tvar (i : Fin (j+1)) : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inr (.inl i))
  let bvar (i : Index n) : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inr (.inr (.inl i)))
  let lvar : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inr (.inr (.inr ())))
  have eqs := feasible_presented P v p a xvar tvar bvar lvar
  apply (exists_finiteCoordinates eqs).congr
  intro x
  simp only [xvar, tvar, bvar, lvar, eval_X, Sum.elim_inl, Sum.elim_inr]
  change (∃ w : Witness n j → ℝ, feasible P v p a x (fun i => w (.inl i))
    (fun i => w (.inr (.inl i))) (w (.inr (.inr ())))) ↔ _
  constructor
  · rintro ⟨w,hpos,hsum,hb,hmin,hx⟩
    let t : BarySimplex j := ⟨fun i => w (.inl i), hpos, hsum⟩
    let b := fun i : Index n => w (.inr (.inl i))
    have same : matrix b = s t := (nearest_coordinates hs t b).mp ⟨hb,hmin⟩
    refine ⟨(t,w (.inr (.inr ()))), funext fun i => ?_⟩
    change w (.inr (.inr ())) * realCoordinates (column (s t) p) (a i) = x i
    rw [← same, column_coordinate, coordinates_matrix]
    exact (hx i).symm
  · rintro ⟨⟨t,l⟩,rfl⟩
    let w : Witness n j → ℝ := Sum.elim t.val (Sum.elim (realCoordinates (s t)) (fun _ => l))
    have nearest := (nearest_coordinates hs t (realCoordinates (s t))).mpr (matrix_coordinates _)
    refine ⟨w, t.property.1, t.property.2, nearest.1, nearest.2, fun i => ?_⟩
    change l * realCoordinates (column (s t) p) (a i) = l * realCoordinates (s t) (columnIndex p (a i))
    rw [column_coordinate]

end W863NearestWordImage

-- W863PivotThin
/- For a controlled nearest word, adjoining one real scale gives a set of
Hausdorff dimension at most the simplex degree plus one. The scale is
unbounded. Projecting onto one more real coordinate gives empty interior. -/

namespace W863PivotThin

open Set OMA.S_wp_hodge_conjecture W863NearestRepresentatives W863VertexRounding
open W863PlanePresentation W863RealEquations W863ProjectiveEuclidean W863SimplexInterior
open scoped ContDiff ENNReal NNReal BigOperators

/-- A pairwise estimate on two indexed families gives a Lipschitz map on the
first range onto the second. Fibers and repeated parameters are allowed. -/
theorem dimH_range_le_of_control {I E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] (u : I → E) (v : I → F) (K : ℝ≥0)
    (control : ∀ i j, dist (v i) (v j) ≤ K * dist (u i) (u j)) :
    dimH (range v) ≤ dimH (range u) := by
  classical
  let g (x : E) := if h : x ∈ range u then v (Classical.choose h) else 0
  have gv (i : I) : g (u i) = v i := by
    have mem : u i ∈ range u := mem_range_self i
    dsimp only [g]
    rw [dif_pos mem]
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    simpa only [Classical.choose_spec mem, dist_self, mul_zero] using
      control (Classical.choose mem) i
  have lip : LipschitzOnWith K g (range u) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simpa only [gv] using control i j
  refine (dimH_mono ?_).trans lip.dimH_image_le
  rintro _ ⟨i,rfl⟩
  exact ⟨u i, mem_range_self i, gv i⟩

/-- Real and imaginary entries of a fixed column, read after real scaling. -/
noncomputable def scaledTuple {n j m : ℕ} (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1))
    (s : Simplex j (HSpace n)) (w : BarySimplex j × ℝ) : Fin m → ℝ :=
  fun k => w.2 * realCoordinates (column (s w.1) p) (a k)

theorem dimH_scaled {n j m : ℕ} (v : Fin (j+1) → HSpace n)
    (s : Simplex j (HSpace n)) (control : TwoPointControl v s)
    (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1)) :
    dimH (range (scaledTuple p a s)) ≤ ((j+1 : ℕ) : ℝ≥0∞) := by
  let affineQuery (z : Param j) : HSpace n := ∑ i, W863Bernstein.coord i z • v i
  have smoothQuery : ContDiff ℝ 1 affineQuery :=
    ContDiff.sum fun i _ => (W863Bernstein.smooth_coord i 1).smul contDiff_const
  let chart (x : Fin (j+1) → ℝ) : ℝ × Ambient n := (x 0, e n (affineQuery (Fin.tail x)))
  have smoothTail : ContDiff ℝ 1 (Fin.tail : (Fin (j+1) → ℝ) → (Fin j → ℝ)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  have smoothChart : ContDiff ℝ 1 chart :=
    (contDiff_apply ℝ ℝ (0 : Fin (j+1))).prodMk
      ((e n).contDiff.comp (smoothQuery.comp smoothTail))
  let query (w : BarySimplex j × ℝ) := (w.2, e n (affineSimplex v w.1))
  let values (w : BarySimplex j × ℝ) := (w.2, e n (s w.1))
  have contained : range query ⊆ range chart := by
    rintro _ ⟨⟨t,b⟩,rfl⟩
    refine ⟨Fin.cons b (affine t), Prod.ext rfl ?_⟩
    apply congrArg (e n)
    change (∑ i, W863Bernstein.coord i (Fin.tail (Fin.cons (α := fun _ : Fin (j+1) => ℝ) b (affine t))) • v i) =
      ∑ i, t.val i • v i
    simp only [Fin.tail_cons, W863Bernstein.coord_affine]
  have pair (z w : BarySimplex j × ℝ) :
      dist (values z) (values w) ≤ (2 : ℝ≥0) * dist (query z) (query w) := by
    change max (dist z.2 w.2) (dist (e n (s z.1)) (e n (s w.1))) ≤
      (2 : ℝ) * max (dist z.2 w.2) (dist (e n (affineSimplex v z.1)) (e n (affineSimplex v w.1)))
    apply max_le
    · have lower := le_max_left (dist z.2 w.2)
        (dist (e n (affineSimplex v z.1)) (e n (affineSimplex v w.1)))
      have nonneg : 0 ≤ dist z.2 w.2 := dist_nonneg
      linarith
    · exact (control z.1 w.1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  let extract (z : ℝ × Ambient n) (k : Fin m) := z.1 * z.2 ((a k).1, (a k).2, p)
  have smoothExtract : ContDiff ℝ 1 extract := by
    apply contDiff_pi.mpr
    intro k
    let L : Ambient n →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (β := fun _ : Index n => ℝ) ((a k).1, (a k).2, p)
    exact contDiff_fst.mul (L.contDiff.comp contDiff_snd)
  have component (M : HSpace n) (c : Bool × Fin (n+1)) :
      e n M (c.1,c.2,p) = realCoordinates (column M p) c := by
    rcases c with ⟨b,i⟩
    cases b <;> rfl
  have imageSub : range (scaledTuple p a s) ⊆ extract '' range values := by
    rintro _ ⟨w,rfl⟩
    refine ⟨values w,mem_range_self w,?_⟩
    funext k
    exact congrArg (fun x : ℝ => w.2 * x) (component (s w.1) (a k))
  calc
    dimH (range (scaledTuple p a s)) ≤ dimH (extract '' range values) := dimH_mono imageSub
    _ ≤ dimH (range values) := smoothExtract.contDiffOn.dimH_image_le convex_univ (subset_univ _)
    _ ≤ dimH (range query) := dimH_range_le_of_control query values 2 pair
    _ ≤ dimH (range chart) := dimH_mono contained
    _ ≤ ((j+1 : ℕ) : ℝ≥0∞) := by simpa only [Module.finrank_fin_fun] using smoothChart.dimH_range_le

/-- Restrictions to any parameter subset satisfy the same empty-interior
conclusion, including an empty subset or a zero-dimensional simplex. -/
theorem interior_empty_of_subset {n j : ℕ} (v : Fin (j+1) → HSpace n)
    (s : Simplex j (HSpace n)) (control : TwoPointControl v s)
    (p : Fin (n+1)) (a : Fin (j+2) → Bool × Fin (n+1))
    {S : Set (Fin (j+2) → ℝ)} (hs : S ⊆ range (scaledTuple p a s)) : interior S = ∅ := by
  by_contra h
  have bound := (dimH_mono hs).trans (dimH_scaled v s control p a)
  rw [Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr h),
    Module.finrank_fin_fun] at bound
  have impossible : j+2 ≤ j+1 := by exact_mod_cast bound
  omega

end W863PivotThin

-- W863OrdinarySupport
/- Ordinary rational cycles have representatives on a common complex
algebraic support of dimension at most their homological degree. For
each controlled nearest word, quantifier elimination supplies its finite
sign descriptions and the Lipschitz estimate gives the empty interiors.
The support is chosen before the cycle. -/
namespace W863OrdinarySupport

open OMA.S_wp_hodge_conjecture W863NearestRepresentatives W863ClosestTube
open W863PlanePresentation W863RealConeParameters

theorem uniform {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (j : ℕ) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
      ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
        ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-a := by
  apply uniform_support_of_controlled_word_bounds hX j
  intro P locus v _ s word control
  let : Nonempty (BarySimplex j) := ⟨_root_.stdSimplex.vertex (0 : Fin (j+1))⟩
  have inside (t : BarySimplex j) : s t ∈ X := by
    rw [locus]
    exact ((word t (s t)).mp rfl).1
  apply W863ProjectorSupport.support_of_thin_columns (fun t => s t) hX.1 inside
  · exact fun p a => W863NearestWordImage.tupleImage_presented word p a
  · intro p a
    exact W863PivotThin.interior_empty_of_subset v s control p a Set.Subset.rfl

/-- The ordinary support step from the second registered reduction. -/
theorem registered : OMA.R_wp_hodge_conjecture_R2.H2 := by
  intro n d X hX k _ _ c hc hz
  obtain ⟨Y,sub,small,represent⟩ := uniform hX (2*k)
  exact ⟨Y,sub,small,represent c hc hz⟩

end W863OrdinarySupport

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2.H2 :=
  W863OrdinarySupport.registered

-- Third-party NOTICE

/-
Forall LeanEval
Copyright 2026 Astrio Labs

This repository includes benchmark material from leanprover/lean-eval.
Copyright 2026 Lean FRO, LLC
Licensed under the Apache License, Version 2.0.

The Submission.lean files replace upstream starter placeholders with the
accepted Forall (Astrio) proofs. Files under Submission/ provide the accepted
proof development. The proof files are unchanged from the original accepted
submission commit c1a049be4d9d780b73b1a2552ebb764e67497f49.

Benchmark statements, support files, and dependency locks retain their original
attribution. See third-party/README.md for their source revisions.
-/

-- Third-party LICENSE

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Astrio, Inc.

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
