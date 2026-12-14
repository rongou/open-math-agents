import OMAReductions.R_mo_382825_R1
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Tietze
import Mathlib.GroupTheory.Exponent
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Perfect
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Separation.Profinite

-- Step mo-382825.R1.H3 of reduction mo-382825.R1.
-- The body below is the ACCEPTED root proof proofs/mo-382825.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_382825); the copy of the reduction namespace
-- OMA.R_mo_382825_R1 that the root inlined is removed because this file imports that module
-- (identical with reductions/mo-382825.R1.lean); and its final theorem is renamed
-- (OMA.solution -> oma_root_main_mo_382825). All credit for the proof goes to its authors.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).


/-!
Character separation is adapted from The pontryagin contributors, shosonoda/pontryagin,
commit 4f72437124104369dc18ac380061bc2006f8e392, under the Apache License 2.0.
Modifications adapt the code to the pinned checker and combine the modules.
The license follows at the end of this file.
-/

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Pontryagin duality for finite abelian groups

For a finite discrete abelian topological group `A`, the canonical evaluation map

`A → PontryaginDual (PontryaginDual A)`,  `a ↦ (χ ↦ χ a)`

is an isomorphism of topological groups.
-/


open Function Multiplicative

namespace PontryaginDual

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

section LocallyCompact

variable [LocallyCompactSpace A]

/-- The canonical evaluation homomorphism from a locally compact abelian group to its double
Pontryagin dual. -/
def eval : A →ₜ* PontryaginDual (PontryaginDual A) where
  toFun a :=
    { toFun := fun χ ↦ χ a
      map_one' := rfl
      map_mul' := fun χ ψ ↦ rfl
      continuous_toFun := by
        change Continuous (fun χ : A →ₜ* Circle ↦ χ a)
        exact continuous_eval_const a }
  map_one' := PontryaginDual.ext fun χ ↦ OneHomClass.map_one χ
  map_mul' a b := PontryaginDual.ext fun χ ↦ MulHomClass.map_mul χ a b
  continuous_toFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    change Continuous (fun p : A × (A →ₜ* Circle) ↦ p.2 p.1)
    exact continuous_eval.comp continuous_swap

@[simp]
theorem eval_apply (a : A) (χ : PontryaginDual A) : eval a χ = χ a := rfl

/-- The inverse of the evaluation map, assuming the two substantive conclusions of Pontryagin
duality: that evaluation is bijective and open. -/
def evalInvOfBijectiveOfIsOpenMap
    (hbij : Function.Bijective (eval : A → PontryaginDual (PontryaginDual A)))
    (hopen : IsOpenMap (eval : A → PontryaginDual (PontryaginDual A))) :
    PontryaginDual (PontryaginDual A) →ₜ* A := by
  let e : A ≃* PontryaginDual (PontryaginDual A) :=
    MulEquiv.ofBijective eval.toMonoidHom hbij
  exact
    { e.symm.toMonoidHom with
      continuous_toFun := (Equiv.continuous_symm_iff e.toEquiv).2 (by
        change IsOpenMap (eval : A → PontryaginDual (PontryaginDual A))
        exact hopen) }

end LocallyCompact

section Finite

variable [DiscreteTopology A]

/-- Regard an additive character of `Additive A` as a continuous character of the
discrete group `A`. -/
private def ofAddChar (f : AddChar (Additive A) Circle) : PontryaginDual A where
  toFun a := f (.ofMul a)
  map_one' := f.map_zero_eq_one
  map_mul' a b := f.map_add_eq_mul (.ofMul a) (.ofMul b)
  continuous_toFun := continuous_of_discreteTopology

@[simp]
private lemma ofAddChar_apply (f : AddChar (Additive A) Circle) (a : A) :
    ofAddChar f a = f (.ofMul a) := rfl

/-- Continuous characters of a discrete group are the same as additive characters of its
additive counterpart. -/
private def equivAddChar : PontryaginDual A ≃ AddChar (Additive A) Circle where
  toFun f :=
    { toFun := fun a ↦ f a.toMul
      map_zero_eq_one' := OneHomClass.map_one f
      map_add_eq_mul' := fun a b ↦ MulHomClass.map_mul f a.toMul b.toMul }
  invFun := ofAddChar
  left_inv _ := PontryaginDual.ext fun _ ↦ rfl
  right_inv _ := AddChar.ext _ _ fun _ ↦ rfl

/-- A finite discrete abelian group and its Pontryagin dual have the same cardinality. -/
private lemma card_dual [Fintype A] :
    Fintype.card (PontryaginDual A) = Fintype.card A := by
  letI : Fintype (Additive A) := Fintype.ofEquiv A Additive.ofMul
  letI : Fintype (AddChar (Additive A) Circle) :=
    Fintype.ofEquiv (AddChar (Additive A) ℂ) AddChar.circleEquivComplex.symm.toEquiv
  calc
    Fintype.card (PontryaginDual A) = Fintype.card (AddChar (Additive A) Circle) :=
      Fintype.card_congr equivAddChar
    _ = Fintype.card (AddChar (Additive A) ℂ) :=
      Fintype.card_congr AddChar.circleEquivComplex.toEquiv
    _ = Fintype.card (Additive A) := AddChar.card_eq
    _ = Fintype.card A := Fintype.card_congr Additive.toMul

private theorem eval_injective [Finite A] :
    Function.Injective (eval : A → PontryaginDual (PontryaginDual A)) := by
  intro a b hab
  have hadd : Additive.ofMul a = Additive.ofMul b := by
    apply AddChar.doubleDualEmb_injective
    apply AddChar.ext _ _
    intro ψ
    let θ : AddChar (Additive A) Circle := AddChar.circleEquivComplex.symm ψ
    have hcircle : θ (.ofMul a) = θ (.ofMul b) := by
      have h := DFunLike.congr_fun hab (ofAddChar θ)
      simpa using h
    rw [← AddChar.circleEquivComplex.apply_symm_apply ψ]
    exact congrArg ((↑) : Circle → ℂ) hcircle
  exact Additive.ofMul.injective hadd

private theorem eval_bijective [Finite A] :
    Function.Bijective (eval : A → PontryaginDual (PontryaginDual A)) := by
  letI := Fintype.ofFinite A
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨eval_injective, ?_⟩
  rw [card_dual, card_dual]

/-- **Pontryagin duality for finite abelian groups.**

The canonical evaluation map identifies a finite discrete abelian group with its double
Pontryagin dual, as a topological group. -/
def dualityEquiv [Finite A] : A ≃ₜ* PontryaginDual (PontryaginDual A) :=
  (MulEquiv.ofBijective eval.toMonoidHom eval_bijective).toContinuousMulEquiv (by simp)

@[simp]
theorem dualityEquiv_apply [Finite A] (a : A) (χ : PontryaginDual A) :
    dualityEquiv a χ = χ a := rfl

end Finite

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Fubini for jointly continuous compactly supported kernels

This file fills a gap in Mathlib (general-purpose material with no project-specific content)
and is a candidate for upstreaming; see `UPSTREAMING.md` for the audit and target locations.

The measure-theoretic workhorse of the project: for a jointly continuous, compactly supported
kernel `F : X → Y → E` on topological spaces equipped with Borel-compatible measures that are
finite on compact sets, the two iterated Bochner integrals agree:

`∫ x, ∫ y, F x y ∂ν ∂μ = ∫ y, ∫ x, F x y ∂μ ∂ν`.

Crucially, there are **no product-measure, product-σ-algebra, (s/σ-)finiteness, regularity or
second-countability hypotheses**: on a general locally compact abelian group (e.g. the
Pontryagin dual of a compact group, which can fail to be σ-compact), Haar measure is not
s-finite and the usual Fubini theorems do not apply. The swap itself is
Mathlib's `MeasureTheory.integral_integral_swap_of_hasCompactSupport` (used directly
downstream); this file provides the slice lemmas that make iterated integrals of
such kernels usable downstream (convolution of `C_c` functions, approximate identities, the
symmetric measure identity):

* slices `F x` and `fun x ↦ F x y` are continuous, compactly supported, hence integrable;
* the partial integrals `fun x ↦ ∫ y, F x y ∂ν` and `fun y ↦ ∫ x, F x y ∂μ` are continuous
  and compactly supported, hence integrable;
* a sup-norm × measure bound for the iterated integral.

## Main statements

* `HasCompactSupport.uncurry_left`, `HasCompactSupport.uncurry_right`: compact support of
  slices.
* `Continuous.integrable_uncurry_left`, `Continuous.integrable_uncurry_right`: integrability
  of slices.
* `continuous_integral_right`, `hasCompactSupport_integral_right`, `integrable_integral_right`
  (and the `_left` counterparts): the partial integrals are continuous, compactly supported,
  integrable.
* `norm_integral_integral_le_of_support_subset`:
  `‖∫ x, ∫ y, F x y ∂ν ∂μ‖ ≤ C * μ.real K₁ * ν.real K₂` for a kernel bounded by `C` and
  supported in `K₁ ×ˢ K₂`.

Everything is stated typeclass-minimally: `OpensMeasurableSpace` plus
`IsFiniteMeasureOnCompacts` suffice for all integrability statements (no `BorelSpace`, no
regularity), and `R1Space` (weaker than `T2Space`) is all that is needed where supports must
be closed off compact sets. In particular all hypotheses hold for Haar measure on a locally
compact Hausdorff group and, more generally, for any Radon-type measure on a locally compact
Hausdorff space.

A nonnegative real-valued version of the swap needs no separate statement: it is the special
case `E = ℝ` (or follows from `E = ℂ` by taking real parts).
-/

open Function MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Slices of compactly supported kernels -/

section Slices

variable {E : Type*} [Zero E] {F : X → Y → E}

/-- The left slices `F x` of a compactly supported kernel `F` are compactly supported. -/
theorem _root_.HasCompactSupport.uncurry_left [R1Space Y] (x : X)
    (hFsupp : HasCompactSupport (uncurry F)) : HasCompactSupport (F x) :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_snd) fun y hy ↦ by
    by_contra h
    have : (x, y) ∈ Function.support (uncurry F) := h
    exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))

/-- The right slices `fun x ↦ F x y` of a compactly supported kernel `F` are compactly
supported. -/
theorem _root_.HasCompactSupport.uncurry_right [R1Space X] (y : Y)
    (hFsupp : HasCompactSupport (uncurry F)) : HasCompactSupport fun x ↦ F x y :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_fst) fun x hx ↦ by
    by_contra h
    have : (x, y) ∈ Function.support (uncurry F) := h
    exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))

/-- A compactly supported kernel is supported in a product of two compact sets, namely the
projections of its topological support. -/
theorem _root_.HasCompactSupport.exists_support_subset_prod
    (hFsupp : HasCompactSupport (uncurry F)) :
    ∃ K₁ K₂, IsCompact K₁ ∧ IsCompact K₂ ∧ Function.support (uncurry F) ⊆ K₁ ×ˢ K₂ :=
  ⟨_, _, hFsupp.isCompact.image continuous_fst, hFsupp.isCompact.image continuous_snd,
    (subset_tsupport _).trans Set.subset_prod⟩

end Slices

/-! ### Integrability of slices and partial integrals -/

section Integrals

variable {E : Type*} [NormedAddCommGroup E] {F : X → Y → E}
  {mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ : Measure X} {ν : Measure Y}

/-- The left slices `F x` of a continuous compactly supported kernel are integrable. -/
theorem _root_.Continuous.integrable_uncurry_left [OpensMeasurableSpace Y] [R1Space Y]
    [IsFiniteMeasureOnCompacts ν] (hF : Continuous (uncurry F))
    (hFsupp : HasCompactSupport (uncurry F)) (x : X) :
    Integrable (F x) ν :=
  (hF.uncurry_left x).integrable_of_hasCompactSupport (hFsupp.uncurry_left x)

/-- The right slices `fun x ↦ F x y` of a continuous compactly supported kernel are
integrable. -/
theorem _root_.Continuous.integrable_uncurry_right [OpensMeasurableSpace X] [R1Space X]
    [IsFiniteMeasureOnCompacts μ] (hF : Continuous (uncurry F))
    (hFsupp : HasCompactSupport (uncurry F)) (y : Y) :
    Integrable (fun x ↦ F x y) μ :=
  (hF.uncurry_right y).integrable_of_hasCompactSupport (hFsupp.uncurry_right y)

variable [NormedSpace ℝ E]

/-- The partial integral `fun x ↦ ∫ y, F x y ∂ν` of a continuous compactly supported kernel
is continuous. -/
theorem continuous_integral_right [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Continuous fun x ↦ ∫ y, F x y ∂ν := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (hFsupp.isCompact.image continuous_snd)
    hF.continuousOn fun p y _ hy ↦ ?_
  by_contra h
  have : (p, y) ∈ Function.support (uncurry F) := h
  exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))

/-- The partial integral `fun y ↦ ∫ x, F x y ∂μ` of a continuous compactly supported kernel
is continuous. -/
theorem continuous_integral_left [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Continuous fun y ↦ ∫ x, F x y ∂μ := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := fun y x ↦ F x y)
    (hFsupp.isCompact.image continuous_fst) (hF.comp continuous_swap).continuousOn
    fun q x _ hx ↦ ?_
  by_contra h
  have : (x, q) ∈ Function.support (uncurry F) := h
  exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))

/-- The partial integral `fun x ↦ ∫ y, F x y ∂ν` of a compactly supported kernel is compactly
supported. -/
theorem hasCompactSupport_integral_right [R1Space X]
    (hFsupp : HasCompactSupport (uncurry F)) :
    HasCompactSupport fun x ↦ ∫ y, F x y ∂ν :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_fst) fun x hx ↦ by
    have h : ∀ y, F x y = 0 := fun y ↦ by
      by_contra h
      have : (x, y) ∈ Function.support (uncurry F) := h
      exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))
    simp [h]

/-- The partial integral `fun y ↦ ∫ x, F x y ∂μ` of a compactly supported kernel is compactly
supported. -/
theorem hasCompactSupport_integral_left [R1Space Y]
    (hFsupp : HasCompactSupport (uncurry F)) :
    HasCompactSupport fun y ↦ ∫ x, F x y ∂μ :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_snd) fun y hy ↦ by
    have h : ∀ x, F x y = 0 := fun x ↦ by
      by_contra h
      have : (x, y) ∈ Function.support (uncurry F) := h
      exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))
    simp [h]

/-- The partial integral `fun x ↦ ∫ y, F x y ∂ν` of a continuous compactly supported kernel
is integrable; in particular the iterated integral `∫ x, ∫ y, F x y ∂ν ∂μ` makes sense. -/
theorem integrable_integral_right [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [R1Space X] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Integrable (fun x ↦ ∫ y, F x y ∂ν) μ :=
  (continuous_integral_right hF hFsupp).integrable_of_hasCompactSupport
    (hasCompactSupport_integral_right hFsupp)

/-- The partial integral `fun y ↦ ∫ x, F x y ∂μ` of a continuous compactly supported kernel
is integrable; in particular the iterated integral `∫ y, ∫ x, F x y ∂μ ∂ν` makes sense. -/
theorem integrable_integral_left [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [R1Space Y] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Integrable (fun y ↦ ∫ x, F x y ∂μ) ν :=
  (continuous_integral_left hF hFsupp).integrable_of_hasCompactSupport
    (hasCompactSupport_integral_left hFsupp)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Sup-norm × measure bound for an iterated integral: if a kernel is bounded by `C` and
supported in `K₁ ×ˢ K₂` with `μ K₁` and `ν K₂` finite, then
`‖∫ x, ∫ y, F x y ∂ν ∂μ‖ ≤ C * μ.real K₁ * ν.real K₂`.

No topological hypotheses are needed; recall `μ.real s = (μ s).toReal`. -/
theorem norm_integral_integral_le_of_support_subset {K₁ : Set X} {K₂ : Set Y}
    (h₁ : μ K₁ ≠ ∞) (h₂ : ν K₂ ≠ ∞)
    (hsupp : Function.support (uncurry F) ⊆ K₁ ×ˢ K₂) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) :
    ‖∫ x, ∫ y, F x y ∂ν ∂μ‖ ≤ C * μ.real K₁ * ν.real K₂ := by
  have h₀ : ∀ x y, x ∉ K₁ ∨ y ∉ K₂ → F x y = 0 := by
    intro x y hxy
    by_contra h
    have hs : (x, y) ∈ Function.support (uncurry F) := h
    rcases hxy with hx | hy
    · exact hx (hsupp hs).1
    · exact hy (hsupp hs).2
  have hinner : ∀ x, ‖∫ y, F x y ∂ν‖ ≤ C * ν.real K₂ := fun x ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ h₀ x y (Or.inr hy)]
    exact norm_setIntegral_le_of_norm_le_const h₂.lt_top fun y _ ↦ hC x y
  have houter : ∀ x ∉ K₁, (∫ y, F x y ∂ν) = 0 := fun x hx ↦ by
    have h : ∀ y, F x y = 0 := fun y ↦ h₀ x y (Or.inl hx)
    simp [h]
  calc ‖∫ x, ∫ y, F x y ∂ν ∂μ‖
      = ‖∫ x in K₁, ∫ y, F x y ∂ν ∂μ‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero houter]
    _ ≤ C * ν.real K₂ * μ.real K₁ :=
        norm_setIntegral_le_of_norm_le_const h₁.lt_top fun x _ ↦ hinner x
    _ = C * μ.real K₁ * ν.real K₂ := by ring

end Integrals

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Normalized bumps and translation operators

Infrastructure for the approximate-identity arguments in the proof of Pontryagin duality for
locally compact abelian groups, stated multiplicatively throughout.

## Main definitions and results

* `exists_normalized_bump`: for every neighborhood `U` of `1` there is a nonnegative continuous
  compactly supported real function `h` with `tsupport h ⊆ U` and `∫ h ∂μ = 1`;
* `mtranslate a f = fun x ↦ f (a⁻¹ * x)`: left translation of functions on a multiplicative
  group, together with its interaction with continuity, supports, integrals and `MemLp`;
* `translateLp μ p a : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ`: left translation as a linear isometry of
  `Lp`, with the identity/composition laws `translateLp_one`, `translateLp_mul`, the a.e.
  description `coeFn_translateLp`, and continuity in the translation parameter,
  `continuous_translateLp`.
-/


open Function MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory

/-! ### Translation of functions -/

section MtranslateCore

variable {G : Type*} [CommGroup G] {E : Type*}

/-- Left translation of a function on a multiplicative group:
`mtranslate a f x = f (a⁻¹ * x)`. -/
def mtranslate (a : G) (f : G → E) : G → E := fun x ↦ f (a⁻¹ * x)

@[simp]
theorem mtranslate_apply (a : G) (f : G → E) (x : G) : mtranslate a f x = f (a⁻¹ * x) := rfl

@[simp]
theorem mtranslate_one (f : G → E) : mtranslate (1 : G) f = f := by
  funext x
  simp [mtranslate]

theorem mtranslate_mtranslate (a b : G) (f : G → E) :
    mtranslate a (mtranslate b f) = mtranslate (a * b) f := by
  funext x
  simp [mtranslate, mul_assoc]

theorem support_mtranslate [Zero E] (a : G) (f : G → E) :
    support (mtranslate a f) = a • support f := by
  ext x
  simp only [mem_support, mtranslate_apply, mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

end MtranslateCore

section MtranslateTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {E : Type*}

theorem _root_.Continuous.mtranslate [TopologicalSpace E] {f : G → E} (hf : Continuous f) (a : G) :
    Continuous (mtranslate a f) :=
  hf.comp (continuous_const_mul a⁻¹)

theorem tsupport_mtranslate [Zero E] (a : G) (f : G → E) :
    tsupport (mtranslate a f) = a • tsupport f :=
  (congrArg closure (support_mtranslate a f)).trans (closure_smul a (support f))

theorem _root_.HasCompactSupport.mtranslate [Zero E] {f : G → E} (hf : HasCompactSupport f)
    (a : G) :
    HasCompactSupport (mtranslate a f) := by
  have h := IsCompact.smul a hf
  rwa [← tsupport_mtranslate] at h

end MtranslateTopology

/-! ### Normalized bumps subordinate to a neighborhood of the identity -/

section Bump

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- For every neighborhood `U` of `1` there is a nonnegative continuous compactly supported
function with support inside `U`, positive integral, normalized to `∫ h ∂μ = 1`. -/
theorem exists_normalized_bump (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ h : G → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ h x) ∧
      tsupport h ⊆ U ∧ ∫ x, h x ∂μ = 1 := by
  -- Shrink `U` to an open set `V ∋ 1` and interpose a compact set `L` with `1 ∈ interior L`.
  obtain ⟨V, hVU, hVopen, hV1⟩ := mem_nhds_iff.mp hU
  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hV1)
  -- Urysohn: a continuous `u` with compact support, `u 1 = 1`, `u = 0` outside `interior L`.
  obtain ⟨u, hu1, hu0, hucomp, hu01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have husupp : tsupport u ⊆ U := by
    have h1 : support u ⊆ interior L := fun x hx ↦ by
      by_contra hxL
      exact hx (hu0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVU)
  have hu_int : Integrable (⇑u) μ := u.continuous.integrable_of_hasCompactSupport hucomp
  have hu_one : (u : G → ℝ) 1 = 1 := hu1 rfl
  have hpos : 0 < ∫ x, u x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1) u.continuous hu_int
      (fun x ↦ (hu01 x).1) (by rw [hu_one]; exact one_ne_zero)
  refine ⟨fun x ↦ (∫ y, u y ∂μ)⁻¹ * u x, continuous_const.mul u.continuous, hucomp.mul_left,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hu01 x).1, ?_, ?_⟩
  · refine (closure_mono fun x hx ↦ ?_).trans husupp
    simp only [mem_support] at hx ⊢
    exact fun h0 ↦ hx (by rw [h0, mul_zero])
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

end Bump

/-! ### Translation, measures and integrals -/

section MtranslateIntegral

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E]

theorem eLpNorm_mtranslate {p : ℝ≥0∞} {f : G → E} (hf : AEStronglyMeasurable f μ) (a : G) :
    eLpNorm (mtranslate a f) p μ = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_mul_left μ a⁻¹)

theorem MemLp.mtranslate {p : ℝ≥0∞} {f : G → E} (hf : MemLp f p μ) (a : G) :
    MemLp (mtranslate a f) p μ :=
  hf.comp_measurePreserving (measurePreserving_mul_left μ a⁻¹)

theorem integral_mtranslate [NormedSpace ℝ E] (a : G) (f : G → E) :
    ∫ x, mtranslate a f x ∂μ = ∫ x, f x ∂μ :=
  integral_mul_left_eq_self f a⁻¹

end MtranslateIntegral

/-! ### Translation as a linear isometry of `Lp` -/

section TranslateLp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Left translation `f ↦ f (a⁻¹ * ·)` as a linear isometry of `Lp ℂ p μ`. -/
def translateLp (a : G) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ where
  toLinearMap :=
    { toFun := Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x) (measurePreserving_mul_left μ a⁻¹)
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have h3 := (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c f)
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • f)
            (measurePreserving_mul_left μ a⁻¹),
          Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹), h3,
          Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x)
            (measurePreserving_mul_left μ a⁻¹) f)] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply]
        rw [hx1, hx3, hx4]
        simp only [Function.comp_apply, Pi.smul_apply, hx2] }
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

theorem translateLp_apply (a : G) (f : Lp ℂ p μ) :
    translateLp μ p a f =
      Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x) (measurePreserving_mul_left μ a⁻¹) f :=
  rfl

/-- Almost everywhere, `translateLp μ p a f` is the translate `mtranslate a ⇑f`. -/
theorem coeFn_translateLp (a : G) (f : Lp ℂ p μ) :
    ⇑(translateLp μ p a f) =ᵐ[μ] mtranslate a ⇑f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

@[simp]
theorem translateLp_one (f : Lp ℂ p μ) : translateLp μ p 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp μ p 1 f] with x hx
  simpa using hx

theorem translateLp_mul (a b : G) (f : Lp ℂ p μ) :
    translateLp μ p (a * b) f = translateLp μ p a (translateLp μ p b f) := by
  refine Lp.ext ?_
  have h3 : (⇑(translateLp μ p b f) ∘ fun x : G ↦ a⁻¹ * x)
      =ᵐ[μ] (mtranslate b ⇑f ∘ fun x : G ↦ a⁻¹ * x) :=
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp μ p b f)
  filter_upwards [coeFn_translateLp μ p (a * b) f,
    coeFn_translateLp μ p a (translateLp μ p b f), h3] with x hx1 hx2 hx3
  have hx3' : (translateLp μ p b f : G → ℂ) (a⁻¹ * x) = mtranslate b (⇑f) (a⁻¹ * x) := hx3
  rw [hx1, hx2]
  simp only [mtranslate_apply]
  rw [hx3']
  simp [mul_assoc]

@[simp]
theorem norm_translateLp (a : G) (f : Lp ℂ p μ) : ‖translateLp μ p a f‖ = ‖f‖ :=
  (translateLp μ p a).norm_map f

variable [LocallyCompactSpace G] [μ.Regular]

/-- For `p ≠ ∞`, translation on `Lp ℂ p μ` is continuous in the translation parameter. -/
theorem continuous_translateLp (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    Continuous fun a : G ↦ translateLp μ p a f := by
  have hgc : Continuous fun a : G ↦ (⟨fun x : G ↦ a⁻¹ * x, by fun_prop⟩ : C(G, G)) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_fst.inv.mul continuous_snd
  simp only [translateLp_apply]
  exact Continuous.compMeasurePreservingLp (continuous_const : Continuous fun _ : G ↦ f) hgc
    (fun a ↦ measurePreserving_mul_left μ a⁻¹) hp

end TranslateLp

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Convolution and the star involution on a locally compact abelian group

For a locally compact Hausdorff abelian group `G` with Haar measure `μ`, this file develops the
convolution product

`mconv μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ`

and the involution `mstar f x = conj (f x⁻¹)`, written multiplicatively throughout, for the two
classes of functions used in the proof of Pontryagin duality: continuous compactly supported
functions and `L²` functions.

## Main definitions

* `mconv μ f g`: the convolution `x ↦ ∫ y, f y * g (y⁻¹ * x) ∂μ`;
* `mstar f`: the involution `x ↦ conj (f x⁻¹)`.

## Main results

For `mstar`: interaction with continuity, supports, integrals (`integral_mstar`) and `Lp`
seminorms (`eLpNorm_mstar`, `MemLp.mstar`).

For convolution of continuous compactly supported functions: `Continuous.mconv`,
`HasCompactSupport.mconv`, `tsupport_mconv_subset`, the integral identities
`integral_mconv_eq_mul` and
`integral_norm_mconv_le`, commutativity `mconv_comm`, associativity `mconv_assoc`, and the
interaction with `mstar` and translation (`mstar_mconv`, `mtranslate_mconv`,
`mconv_mtranslate`).

For convolution of `L²` functions: convolution is everywhere defined with the pointwise
Cauchy–Schwarz bound `norm_mconv_le_of_memLp_two`, it is continuous
(`continuous_mconv_of_memLp_two`), it only depends on the a.e. classes (`mconv_congr_ae`), and
`mconv μ f (mstar f) 1 = ∫ ‖f‖²` (`mconv_mstar_self_one`).

All iterated-integral manipulations go through Mathlib's
`integral_integral_swap_of_hasCompactSupport` (with the slice API of
`Pontryagin.Mathlib.CcFubini`); no product
measures or σ-finiteness assumptions are used anywhere.
-/


open Function MeasureTheory Set Topology Filter
open scoped ENNReal Pointwise ComplexConjugate

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

namespace MeasureTheory

/-! ### The involution `mstar` -/

section MstarDef

variable {G : Type*} [CommGroup G]

/-- The star involution on complex-valued functions on a multiplicative group:
`mstar f x = conj (f x⁻¹)`. -/
def mstar (f : G → ℂ) : G → ℂ := fun x => conj (f x⁻¹)

@[simp]
theorem mstar_apply (f : G → ℂ) (x : G) : mstar f x = conj (f x⁻¹) := rfl

@[simp]
theorem mstar_mstar (f : G → ℂ) : mstar (mstar f) = f := by
  funext x
  simp

end MstarDef

section MstarTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {f : G → ℂ}

theorem _root_.Continuous.mstar (hf : Continuous f) : Continuous (mstar f) :=
  Complex.continuous_conj.comp (hf.comp continuous_inv)

theorem tsupport_mstar (f : G → ℂ) : tsupport (mstar f) = (tsupport f)⁻¹ := by
  have hsupp : support (mstar f) = (support f)⁻¹ := by
    ext x
    simp only [mem_support, mstar_apply, ne_eq, starRingEnd_apply, star_eq_zero, Set.mem_inv]
  unfold tsupport
  rw [hsupp, ← inv_closure]

theorem _root_.HasCompactSupport.mstar (hf : HasCompactSupport f) :
    HasCompactSupport (mstar f) := by
  have h := IsCompact.inv hf
  rwa [← tsupport_mstar] at h

end MstarTopology

/-! ### Convolution: definition -/

section MconvDef

variable {G : Type*} [CommGroup G] [MeasurableSpace G]

/-- The convolution of two complex-valued functions on a multiplicative group with respect to a
measure `μ`: `mconv μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ`. -/
def mconv (μ : Measure G) (f g : G → ℂ) : G → ℂ := fun x => ∫ y, f y * g (y⁻¹ * x) ∂μ

theorem mconv_apply (μ : Measure G) (f g : G → ℂ) (x : G) :
    mconv μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := rfl

end MconvDef

/-! ### The convolution kernel `(x, y) ↦ f y * g (y⁻¹ * x)` -/

section Kernel

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {f g : G → ℂ}

/-- The convolution kernel of two continuous functions is continuous. -/
theorem mconv_kernel_continuous (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry fun x y : G => f y * g (y⁻¹ * x)) :=
  (hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))

/-- The convolution kernel of `f` and `g` is supported in
`(tsupport f * tsupport g) ×ˢ tsupport f`. -/
theorem mconv_kernel_support_subset :
    support (uncurry fun x y : G => f y * g (y⁻¹ * x)) ⊆
      (tsupport f * tsupport g) ×ˢ tsupport f := by
  rintro ⟨x, y⟩ hp
  have hp' : f y * g (y⁻¹ * x) ≠ 0 := hp
  have h1 : y ∈ tsupport f := subset_tsupport f (mem_support.mpr (left_ne_zero_of_mul hp'))
  have h2 : y⁻¹ * x ∈ tsupport g :=
    subset_tsupport g (mem_support.mpr (right_ne_zero_of_mul hp'))
  refine Set.mem_prod.mpr ⟨?_, h1⟩
  have h3 := Set.mul_mem_mul h1 h2
  rwa [mul_inv_cancel_left] at h3

/-- The convolution kernel of two compactly supported functions is compactly supported. -/
private theorem mconv_kernel_hasCompactSupport (hf' : HasCompactSupport f)
    (hg' : HasCompactSupport g) :
    HasCompactSupport (uncurry fun x y : G => f y * g (y⁻¹ * x)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) mconv_kernel_support_subset

end Kernel

/-! ### Convolution and `mstar` on a locally compact abelian group with Haar measure -/

section Haar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-! #### `mstar`, measures and integrals -/

theorem integral_mstar (f : G → ℂ) : ∫ x, mstar f x ∂μ = conj (∫ x, f x ∂μ) :=
  (integral_inv_eq_self (fun x => conj (f x)) μ).trans integral_conj

/-- The map `y ↦ y⁻¹ * x` preserves any regular Haar measure on an abelian group. -/
theorem measurePreserving_inv_mul (x : G) : MeasurePreserving (fun y => y⁻¹ * x) μ μ :=
  (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)

theorem eLpNorm_comp_inv {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : G → E}
    (hf : AEStronglyMeasurable f μ) : eLpNorm (fun x => f x⁻¹) p μ = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_inv μ)

theorem MemLp.comp_inv {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : G → E}
    (hf : MemLp f p μ) : MemLp (fun x => f x⁻¹) p μ :=
  hf.comp_measurePreserving (Measure.measurePreserving_inv μ)

theorem eLpNorm_mstar {p : ℝ≥0∞} {f : G → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (mstar f) p μ = eLpNorm f p μ :=
  (eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp)).trans (eLpNorm_comp_inv μ hf)

theorem MemLp.mstar {p : ℝ≥0∞} {f : G → ℂ} (hf : MemLp f p μ) :
    MemLp (mstar f) p μ :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable (hf.comp_inv μ).1,
    by rw [eLpNorm_mstar μ hf.1]; exact hf.2⟩

theorem eLpNorm_shift {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {g : G → E}
    (hg : AEStronglyMeasurable g μ) (x : G) :
    eLpNorm (fun y => g (y⁻¹ * x)) p μ = eLpNorm g p μ :=
  eLpNorm_comp_measurePreserving hg (measurePreserving_inv_mul μ x)

theorem MemLp.shift {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {g : G → E}
    (hg : MemLp g p μ) (x : G) : MemLp (fun y => g (y⁻¹ * x)) p μ :=
  hg.comp_measurePreserving (measurePreserving_inv_mul μ x)

/-- For `g ∈ L²`, the shifted function `y ↦ g (y⁻¹ * x)` is again in `L²`. -/
theorem memLp_two_shift {g : G → ℂ} (hg : MemLp g 2 μ) (x : G) :
    MemLp (fun y => g (y⁻¹ * x)) 2 μ :=
  hg.shift μ x

/-- Shifting `y ↦ g (y⁻¹ * x)` preserves the `L²` norm. -/
theorem eLpNorm_two_shift {g : G → ℂ} (hg : MemLp g 2 μ) (x : G) :
    eLpNorm (fun y => g (y⁻¹ * x)) 2 μ = eLpNorm g 2 μ :=
  eLpNorm_shift μ hg.1 x

/-- Convolution only depends on the almost-everywhere classes of its arguments, pointwise. -/
theorem mconv_congr_ae {f f' g g' : G → ℂ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    mconv μ f g = mconv μ f' g' := by
  funext x
  refine integral_congr_ae ?_
  have h : (fun y => g (y⁻¹ * x)) =ᵐ[μ] fun y => g' (y⁻¹ * x) :=
    (measurePreserving_inv_mul μ x).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hf, h] with y hy1 hy2
  exact congrArg₂ (· * ·) hy1 hy2

/-! #### The fundamental integral identity for the convolution kernel -/

/-- For continuous compactly supported `f g : G → ℂ`,
`∫ x ∫ y, f y * g (y⁻¹ x) = (∫ f) * (∫ g)`. -/
private theorem integral_integral_mconv_kernel {f g : G → ℂ}
    (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, ∫ y, f y * g (y⁻¹ * x) ∂μ ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  refine (integral_integral_swap_of_hasCompactSupport
    (mconv_kernel_continuous hf hg) (mconv_kernel_hasCompactSupport hf' hg')).trans ?_
  calc ∫ y, ∫ x, f y * g (y⁻¹ * x) ∂μ ∂μ
      = ∫ y, f y * ∫ x, g x ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change ∫ x, f y * g (y⁻¹ * x) ∂μ = f y * ∫ x, g x ∂μ
        rw [integral_const_mul, integral_mul_left_eq_self g y⁻¹]
    _ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := integral_mul_const _ f

/-! #### Convolution of continuous compactly supported functions -/

variable {f g h : G → ℂ}

/-- The convolution of two continuous compactly supported functions is continuous. -/
theorem _root_.Continuous.mconv (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) : Continuous (mconv μ f g) :=
  continuous_integral_right (mconv_kernel_continuous hf hg)
    (mconv_kernel_hasCompactSupport hf' hg')

/-- The convolution of two compactly supported functions is compactly supported. -/
theorem _root_.HasCompactSupport.mconv (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    HasCompactSupport (mconv μ f g) :=
  hasCompactSupport_integral_right (mconv_kernel_hasCompactSupport hf' hg')

/-- The support of a convolution is contained in the product of the supports. -/
theorem tsupport_mconv_subset (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    tsupport (mconv μ f g) ⊆ tsupport f * tsupport g := by
  refine closure_minimal (fun x hx => ?_) (hf'.isCompact.mul hg'.isCompact).isClosed
  by_contra hxmem
  have hzero : ∀ y, f y * g (y⁻¹ * x) = 0 := fun y => by
    by_contra hy
    refine hxmem ?_
    have h1 : y ∈ tsupport f := subset_tsupport f (mem_support.mpr (left_ne_zero_of_mul hy))
    have h2 : y⁻¹ * x ∈ tsupport g :=
      subset_tsupport g (mem_support.mpr (right_ne_zero_of_mul hy))
    have h3 := Set.mul_mem_mul h1 h2
    rwa [mul_inv_cancel_left] at h3
  exact hx (by simp [mconv_apply, hzero])

/-- `∫ (f ⋆ g) = (∫ f) * (∫ g)` for continuous compactly supported functions. -/
theorem integral_mconv_eq_mul (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, mconv μ f g x ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ :=
  integral_integral_mconv_kernel μ hf hf' hg hg'

/-- The `L¹`-norm bound `‖f ⋆ g‖₁ ≤ ‖f‖₁ * ‖g‖₁` for continuous compactly supported
functions. -/
theorem integral_norm_mconv_le (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, ‖mconv μ f g x‖ ∂μ ≤ (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := by
  have hFc : Continuous (uncurry fun x y : G => ‖f y * g (y⁻¹ * x)‖) :=
    (mconv_kernel_continuous hf hg).norm
  have hFsupp : HasCompactSupport (uncurry fun x y : G => ‖f y * g (y⁻¹ * x)‖) :=
    (mconv_kernel_hasCompactSupport hf' hg').norm
  have h1 : Integrable (fun x => ‖mconv μ f g x‖) μ :=
    ((hf.mconv μ hf' hg hg').integrable_of_hasCompactSupport (hf'.mconv μ hg')).norm
  have h2 : Integrable (fun x => ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ) μ :=
    integrable_integral_right hFc hFsupp
  have h3 : ∀ x, ‖mconv μ f g x‖ ≤ ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ := fun x =>
    norm_integral_le_integral_norm _
  calc ∫ x, ‖mconv μ f g x‖ ∂μ
      ≤ ∫ x, ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ ∂μ := integral_mono h1 h2 h3
    _ = ∫ y, ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hFc hFsupp
    _ = ∫ y, ‖f y‖ * ∫ x, ‖g x‖ ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ = ‖f y‖ * ∫ x, ‖g x‖ ∂μ
        calc ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ
            = ∫ x, ‖f y‖ * ‖g (y⁻¹ * x)‖ ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              exact norm_mul _ _
          _ = ‖f y‖ * ∫ x, ‖g (y⁻¹ * x)‖ ∂μ := integral_const_mul _ _
          _ = ‖f y‖ * ∫ x, ‖g x‖ ∂μ := by
              rw [integral_mul_left_eq_self (fun x => ‖g x‖) y⁻¹]
    _ = (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := integral_mul_const _ _

/-- Convolution is commutative. -/
theorem mconv_comm (f g : G → ℂ) : mconv μ f g = mconv μ g f := by
  funext x
  refine Eq.trans (integral_div_left_eq_self (fun y => f y * g (y⁻¹ * x)) μ x).symm ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [div_eq_mul_inv, mul_comm]

/-- Convolution of continuous compactly supported functions is associative.

(The hypothesis `hh'` is not needed by the proof, but is kept for a symmetric API.) -/
theorem mconv_assoc (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g)
    (hh : Continuous h) (hh' : HasCompactSupport h) :
    mconv μ (mconv μ f g) h = mconv μ f (mconv μ g h) := by
  funext x
  have hKc : Continuous (uncurry fun z y : G => f y * g (y⁻¹ * z) * h (z⁻¹ * x)) :=
    ((hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))).mul
      (hh.comp (continuous_fst.inv.mul continuous_const))
  have hKsupp : HasCompactSupport (uncurry fun z y : G => f y * g (y⁻¹ * z) * h (z⁻¹ * x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) fun p hp => ?_
    have hp' : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
    exact mconv_kernel_support_subset hp'
  calc mconv μ (mconv μ f g) h x
      = ∫ z, (∫ y, f y * g (y⁻¹ * z) ∂μ) * h (z⁻¹ * x) ∂μ := rfl
    _ = ∫ z, ∫ y, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ z, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hKc hKsupp
    _ = ∫ y, f y * ∫ z, g z * h (z⁻¹ * (y⁻¹ * x)) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        calc ∫ z, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ
            = ∫ z, f y * (g (y⁻¹ * z) * h (z⁻¹ * x)) ∂μ := by simp_rw [mul_assoc]
          _ = f y * ∫ z, g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ := integral_const_mul _ _
          _ = f y * ∫ z, g z * h (z⁻¹ * (y⁻¹ * x)) ∂μ := by
              refine congrArg (f y * ·) ?_
              refine Eq.trans
                (integral_mul_left_eq_self (fun z => g (y⁻¹ * z) * h (z⁻¹ * x)) y).symm ?_
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              simp [mul_assoc]
    _ = mconv μ f (mconv μ g h) x := rfl

/-- `mstar` is an anti-involution for convolution; by commutativity, it simply distributes. -/
theorem mstar_mconv (f g : G → ℂ) : mstar (mconv μ f g) = mconv μ (mstar f) (mstar g) := by
  funext x
  calc mstar (mconv μ f g) x
      = conj (∫ y, f y * g (y⁻¹ * x⁻¹) ∂μ) := rfl
    _ = ∫ y, conj (f y * g (y⁻¹ * x⁻¹)) ∂μ := integral_conj.symm
    _ = ∫ y, conj (f y⁻¹ * g ((y⁻¹)⁻¹ * x⁻¹)) ∂μ :=
        (integral_inv_eq_self (fun y => conj (f y * g (y⁻¹ * x⁻¹))) μ).symm
    _ = ∫ y, mstar f y * mstar g (y⁻¹ * x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_comm]

/-- Translation acts on convolutions through the left factor. -/
theorem mtranslate_mconv (a : G) (f g : G → ℂ) :
    mtranslate a (mconv μ f g) = mconv μ (mtranslate a f) g := by
  funext x
  calc mtranslate a (mconv μ f g) x
      = ∫ y, f y * g (y⁻¹ * (a⁻¹ * x)) ∂μ := rfl
    _ = ∫ y, f (a⁻¹ * (a * y)) * g ((a * y)⁻¹ * x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_assoc]
    _ = ∫ y, f (a⁻¹ * y) * g (y⁻¹ * x) ∂μ :=
        integral_mul_left_eq_self (fun y => f (a⁻¹ * y) * g (y⁻¹ * x)) a
    _ = mconv μ (mtranslate a f) g x := rfl

/-- Translation acts on convolutions through the right factor. -/
theorem mconv_mtranslate (a : G) (f g : G → ℂ) :
    mtranslate a (mconv μ f g) = mconv μ f (mtranslate a g) := by
  funext x
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f y * g (y⁻¹ * (a⁻¹ * x)) = f y * mtranslate a g (y⁻¹ * x)
  rw [mtranslate_apply, mul_left_comm y⁻¹ a⁻¹ x]

/-! #### Convolution of `L²` functions -/

/-- The convolution of two `L²` functions, evaluated at `x`, is the `L²` inner product of
`star f` and the translate by `x` of `y ↦ g y⁻¹`. -/
private theorem mconv_apply_eq_inner {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) :
    mconv μ f g x = inner ℂ (MemLp.toLp (star f) hf.star)
      (translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hu := MemLp.coeFn_toLp hf.star
  have hv0 := MemLp.coeFn_toLp (hg.comp_inv μ)
  have hv1 := coeFn_translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))
  have hv2 : mtranslate x ⇑(MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))
      =ᵐ[μ] mtranslate x fun y => g y⁻¹ :=
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp hv0
  filter_upwards [hu, hv1.trans hv2] with y hy1 hy2
  rw [RCLike.inner_apply, hy1, hy2]
  simp only [mtranslate_apply, Pi.star_apply, RCLike.star_def, RCLike.conj_conj,
    mul_inv_rev, inv_inv]
  exact mul_comm _ _

/-- Pointwise Cauchy–Schwarz bound for the convolution of two `L²` functions. -/
theorem norm_mconv_le_of_memLp_two {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) :
    ‖mconv μ f g x‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  rw [mconv_apply_eq_inner μ hf hg x]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [norm_translateLp, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_star, eLpNorm_comp_inv μ hg.1]

/-- The convolution of two `L²` functions is continuous. -/
theorem continuous_mconv_of_memLp_two {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Continuous (mconv μ f g) := by
  have key : mconv μ f g = fun x => inner ℂ (MemLp.toLp (star f) hf.star)
      (translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))) :=
    funext fun x => mconv_apply_eq_inner μ hf hg x
  rw [key]
  exact continuous_const.inner
    (continuous_translateLp μ 2 ENNReal.ofNat_ne_top
      (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ)))

/-- At the identity, `f ⋆ (mstar f)` is the squared `L²` norm of `f`. -/
theorem mconv_mstar_self_one (f : G → ℂ) :
    mconv μ f (mstar f) 1 = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt : ∀ y : G, f y * mstar f (y⁻¹ * 1) = ((‖f y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [mstar_apply, mul_one, inv_inv, RCLike.mul_conj]
    norm_cast
  calc mconv μ f (mstar f) 1
      = ∫ y, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact hpt y
    _ = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal

end Haar

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Functions of positive type on a locally compact abelian group

A function `f : G → ℂ` on a group `G` is of *positive type* (or *positive-definite*) if all the
finite matrices `(f ((x i)⁻¹ * x j))_{i j}` are positive semidefinite:

`0 ≤ ∑ i, ∑ j, conj (c i) * c j * f ((x i)⁻¹ * x j)`

for all `x : Fin n → G` and `c : Fin n → ℂ`, the inequality being in the partial order of
`Complex.partialOrder` (available with `open scoped ComplexOrder`).

## Main definitions and results

* `IsPositiveType f`: the definition above.

Elementary consequences (pure algebra):

* `IsPositiveType.apply_one_nonneg`: `0 ≤ f 1`;
* `IsPositiveType.apply_inv`: `f x⁻¹ = conj (f x)` (hermitian symmetry);
* `IsPositiveType.norm_apply_le`: `‖f x‖ ≤ (f 1).re`;
* `isPositiveType_zero`, `IsPositiveType.add`, `IsPositiveType.smul_of_nonneg`: positive-type
  functions form a cone;
* `isPositiveType_char`: every continuous character is of positive type;
* `isPositiveType_integral_char`: `x ↦ ∫ χ, χ x ∂σ` is of positive type for every finite
  measure `σ` on the Pontryagin dual (one half of Bochner's theorem).

Convolution squares (with a regular Haar measure `μ`):

* `isPositiveType_mconv_mstar_of_memLp_two`: `g ⋆ g^*` is of positive type for `g ∈ L²(μ)`;
* `isPositiveType_mconv_mstar`: the same for continuous compactly supported `g`.

Uniform-continuity helpers (of independent use):

* `Continuous.exists_nhds_one_forall_norm_sub_le`: a continuous compactly supported function on
  a topological abelian group is uniformly continuous, in ε-neighborhood form;
* `Continuous.exists_nhds_one_forall_norm_sub_le_of_isCompact`: uniform continuity of an
  arbitrary continuous function on a compact set, in the same form.

The key bridge from finite sums to integrals, used by the Bochner layer:

* `IsPositiveType.integral_mconv_nonneg`: for `φ` continuous of positive type and `f`
  continuous compactly supported, `0 ≤ ∫ x, ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ`;
* `IsPositiveType.integral_mconv_mstar_mul_nonneg`: equivalently,
  `0 ≤ ∫ x, mconv μ (mstar f) f x * φ x ∂μ`.

The proof of `IsPositiveType.integral_mconv_nonneg` is a Riemann-sum approximation: the
compactly supported kernel is approximated, uniformly up to `ε`, by its values on a finite
Borel partition of `tsupport f` subordinate to translates of a small neighborhood of `1`, and
each Riemann sum is nonnegative by `IsPositiveType`. No product measures are used anywhere.
-/


open Function MeasureTheory Set Topology Filter
open scoped ENNReal Pointwise ComplexConjugate ComplexOrder Uniformity

-- The measure-theoretic sections deliberately use one coarse hypothesis block (locally compact
-- Hausdorff abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

/-! ### Definition and elementary consequences -/

section Algebra

variable {G : Type*} [CommGroup G]

/-- A function `f : G → ℂ` is of *positive type* if every matrix `(f ((x i)⁻¹ * x j))_{i j}` is
positive semidefinite. The inequality lives in the partial order of `ComplexOrder`; in
particular each such sum is real. -/
def IsPositiveType (f : G → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → G) (c : Fin n → ℂ),
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * f ((x i)⁻¹ * x j)

theorem IsPositiveType.apply_one_nonneg {f : G → ℂ} (hf : IsPositiveType f) : 0 ≤ f 1 := by
  simpa using hf 1 (fun _ => 1) fun _ => 1

/-- The `2 × 2` positivity condition, at the points `1` and `x`. -/
private theorem IsPositiveType.sum_two {f : G → ℂ} (hf : IsPositiveType f) (x : G)
    (c₁ c₂ : ℂ) :
    0 ≤ conj c₁ * c₁ * f 1 + conj c₁ * c₂ * f x + conj c₂ * c₁ * f x⁻¹ +
      conj c₂ * c₂ * f 1 := by
  have h := hf 2 ![1, x] ![c₁, c₂]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_one, one_mul, mul_one, inv_mul_cancel] at h
  calc (0 : ℂ) ≤ _ := h
    _ = conj c₁ * c₁ * f 1 + conj c₁ * c₂ * f x + conj c₂ * c₁ * f x⁻¹ +
        conj c₂ * c₂ * f 1 := by ring

/-- A function of positive type is hermitian: `f x⁻¹ = conj (f x)`. -/
theorem IsPositiveType.apply_inv {f : G → ℂ} (hf : IsPositiveType f) (x : G) :
    f x⁻¹ = conj (f x) := by
  have him1 : (f 1).im = 0 := ((Complex.nonneg_iff.mp hf.apply_one_nonneg).2).symm
  have h1 := hf.sum_two x 1 1
  have h2 := hf.sum_two x 1 Complex.I
  simp only [map_one, one_mul, mul_one, Complex.conj_I] at h1 h2
  -- imaginary part of the first inequality: `im (f x) + im (f x⁻¹) = 0`
  have e1 : (f x).im + (f x⁻¹).im = 0 := by
    have := (Complex.nonneg_iff.mp h1).2
    simp only [Complex.add_im, him1] at this
    linarith
  -- imaginary part of the second inequality: `re (f x) - re (f x⁻¹) = 0`
  have e2 : (f x).re - (f x⁻¹).re = 0 := by
    have := (Complex.nonneg_iff.mp h2).2
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.mul_re, him1] at this
    linarith
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

/-- A function of positive type attains its maximal modulus at `1`: `‖f x‖ ≤ (f 1).re`. -/
theorem IsPositiveType.norm_apply_le {f : G → ℂ} (hf : IsPositiveType f) (x : G) :
    ‖f x‖ ≤ (f 1).re := by
  have h1 : 0 ≤ (f 1).re := (Complex.nonneg_iff.mp hf.apply_one_nonneg).1
  rcases eq_or_ne (f x) 0 with h | h
  · simpa [h] using h1
  -- apply the `2 × 2` condition with `c₁ = ‖f x‖` and `c₂ = -conj (f x)`
  set N : ℂ := ((‖f x‖ : ℝ) : ℂ) with hN
  have key := hf.sum_two x N (-conj (f x))
  have cm : conj (f x) * f x = N * N := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast [hN]
    ring
  have e : conj N * N * f 1 + conj N * (-conj (f x)) * f x + conj (-conj (f x)) * N * f x⁻¹ +
      conj (-conj (f x)) * (-conj (f x)) * f 1 = 2 * (N * N) * f 1 - 2 * (N * (N * N)) := by
    rw [hf.apply_inv x]
    simp only [map_neg, Complex.conj_conj, hN, Complex.conj_ofReal]
    linear_combination (f 1 - 2 * ((‖f x‖ : ℝ) : ℂ)) * cm
  rw [e] at key
  have key2 : 0 ≤ ((2 * ‖f x‖ * ‖f x‖ : ℝ) : ℂ) * f 1 - ((2 * ‖f x‖ * ‖f x‖ * ‖f x‖ : ℝ) : ℂ) := by
    convert key using 2 <;> · push_cast [hN]; ring
  have hre := (Complex.nonneg_iff.mp key2).1
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  have hp : 0 < ‖f x‖ := norm_pos_iff.mpr h
  have h2 : 0 < 2 * ‖f x‖ * ‖f x‖ := by positivity
  refine le_of_mul_le_mul_left ?_ h2
  linarith

theorem isPositiveType_zero : IsPositiveType (0 : G → ℂ) := by
  intro n x c
  simp

theorem IsPositiveType.add {f g : G → ℂ} (hf : IsPositiveType f) (hg : IsPositiveType g) :
    IsPositiveType (f + g) := by
  intro n x c
  have key : ∑ i, ∑ j, conj (c i) * c j * (f + g) ((x i)⁻¹ * x j) =
      (∑ i, ∑ j, conj (c i) * c j * f ((x i)⁻¹ * x j)) +
        ∑ i, ∑ j, conj (c i) * c j * g ((x i)⁻¹ * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [key]
  exact add_nonneg (hf n x c) (hg n x c)

theorem IsPositiveType.smul_of_nonneg {f : G → ℂ} (hf : IsPositiveType f) {r : ℝ}
    (hr : 0 ≤ r) : IsPositiveType (r • f) := by
  intro n x c
  have key : ∑ i, ∑ j, conj (c i) * c j * (r • f) ((x i)⁻¹ * x j) =
      (r : ℂ) * ∑ i, ∑ j, conj (c i) * c j * f ((x i)⁻¹ * x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, Complex.real_smul]
    ring
  rw [key]
  exact mul_nonneg (by exact_mod_cast hr) (hf n x c)

end Algebra

/-! ### Characters and integrals of characters are of positive type -/

section Characters

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The fundamental algebraic identity behind `isPositiveType_char`: the positive-type double
sum of a character is `conj S * S` for `S = ∑ i, c i * χ (x i)`. -/
private theorem sum_sum_char_eq (χ : PontryaginDual G) {n : ℕ} (x : Fin n → G)
    (c : Fin n → ℂ) :
    ∑ i, ∑ j, conj (c i) * c j * ((χ ((x i)⁻¹ * x j) : ℂ)) =
      conj (∑ i, c i * χ (x i)) * ∑ i, c i * χ (x i) := by
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hval : ((χ ((x i)⁻¹ * x j) : ℂ)) = conj ((χ (x i) : ℂ)) * (χ (x j) : ℂ) := by
    rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [hval, map_mul]
  ring

/-- Continuous characters are of positive type. -/
theorem isPositiveType_char (χ : PontryaginDual G) :
    IsPositiveType (fun x => (χ x : ℂ)) := by
  intro n x c
  rw [sum_sum_char_eq χ x c]
  simpa only [starRingEnd_apply] using star_mul_self_nonneg (∑ i, c i * (χ (x i) : ℂ))

/-- One half of Bochner's theorem: for a finite measure `σ` on the Pontryagin dual, the
function `x ↦ ∫ χ, χ x ∂σ` is of positive type. -/
theorem isPositiveType_integral_char {mΓ : MeasurableSpace (PontryaginDual G)}
    [OpensMeasurableSpace (PontryaginDual G)] (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] :
    IsPositiveType (fun x => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) := by
  intro n x c
  have hcont : ∀ z : G, Continuous fun χ : PontryaginDual G => (χ z : ℂ) := fun z => by
    refine continuous_subtype_val.comp ?_
    change Continuous fun χ : G →ₜ* Circle => χ z
    exact continuous_eval_const z
  have hint : ∀ z : G, Integrable (fun χ : PontryaginDual G => (χ z : ℂ)) σ := fun z => by
    refine (integrable_const (1 : ℝ)).mono' (hcont z).aestronglyMeasurable ?_
    exact Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ z))
  calc ∑ i, ∑ j, conj (c i) * c j * ∫ χ : PontryaginDual G, (χ ((x i)⁻¹ * x j) : ℂ) ∂σ
      = ∫ χ : PontryaginDual G, ∑ i, ∑ j, conj (c i) * c j * (χ ((x i)⁻¹ * x j) : ℂ) ∂σ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          ((hint _).const_mul _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => ((hint _).const_mul _)]
        exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    _ = ∫ χ : PontryaginDual G, ((‖∑ i, c i * (χ (x i) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂σ := by
        congr 1
        funext χ
        rw [sum_sum_char_eq χ x c, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((∫ χ : PontryaginDual G, ‖∑ i, c i * (χ (x i) : ℂ)‖ ^ 2 ∂σ : ℝ) : ℂ) :=
        integral_ofReal
    _ ≥ 0 := by
        rw [ge_iff_le, Complex.zero_le_real]
        exact integral_nonneg fun χ => sq_nonneg _

end Characters

/-! ### Convolution squares are of positive type -/

section ConvolutionSquare

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- For `g ∈ L²(μ)`, the convolution square `g ⋆ g^*` is of positive type. -/
theorem isPositiveType_mconv_mstar_of_memLp_two {g : G → ℂ} (hg : MemLp g 2 μ) :
    IsPositiveType (mconv μ g (mstar g)) := by
  intro n x c
  -- the summand functions `Q i = conj (c i) * g ((x i)⁻¹ * ·)`, all in `L²`
  set Q : Fin n → G → ℂ := fun i y => conj (c i) * g ((x i)⁻¹ * y) with hQdef
  have hQ : ∀ i, MemLp (Q i) 2 μ := fun i => (MemLp.mtranslate μ hg (x i)).const_mul _
  have hint : ∀ i j : Fin n, Integrable (fun y => Q i y * conj (Q j y)) μ := fun i j =>
    (hQ i).integrable_mul ((hQ j).star)
  -- each convolution value is an integral of a product of shifted copies of `g`
  have hterm : ∀ i j : Fin n, conj (c i) * c j * mconv μ g (mstar g) ((x i)⁻¹ * x j) =
      ∫ y, Q i y * conj (Q j y) ∂μ := by
    intro i j
    have h1 : mconv μ g (mstar g) ((x i)⁻¹ * x j) =
        ∫ y, g ((x i)⁻¹ * y) * conj (g ((x j)⁻¹ * y)) ∂μ := by
      calc mconv μ g (mstar g) ((x i)⁻¹ * x j)
          = ∫ y, g ((x i)⁻¹ * (x i * y)) * conj (g ((x j)⁻¹ * (x i * y))) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            change g y * mstar g (y⁻¹ * ((x i)⁻¹ * x j)) = _
            rw [mstar_apply]
            congr 2
            · rw [inv_mul_cancel_left]
            · simp [mul_inv_rev, mul_comm, mul_assoc, mul_left_comm]
        _ = ∫ y, g ((x i)⁻¹ * y) * conj (g ((x j)⁻¹ * y)) ∂μ :=
            integral_mul_left_eq_self
              (fun y => g ((x i)⁻¹ * y) * conj (g ((x j)⁻¹ * y))) (x i)
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hQdef, map_mul, Complex.conj_conj]
    ring
  calc ∑ i, ∑ j, conj (c i) * c j * mconv μ g (mstar g) ((x i)⁻¹ * x j)
      = ∑ i, ∑ j, ∫ y, Q i y * conj (Q j y) ∂μ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∫ y, ∑ i, ∑ j, Q i y * conj (Q j y) ∂μ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
        exact Finset.sum_congr rfl fun i _ =>
          (integral_finsetSum _ fun j _ => hint i j).symm
    _ = ∫ y, ((‖∑ i, Q i y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1
        funext y
        rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((∫ y, ‖∑ i, Q i y‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
    _ ≥ 0 := by
        rw [ge_iff_le, Complex.zero_le_real]
        exact integral_nonneg fun y => sq_nonneg _

/-- For continuous compactly supported `g`, the convolution square `g ⋆ g^*` is of positive
type. -/
theorem isPositiveType_mconv_mstar {g : G → ℂ} (hg : Continuous g)
    (hg' : HasCompactSupport g) : IsPositiveType (mconv μ g (mstar g)) :=
  isPositiveType_mconv_mstar_of_memLp_two μ (hg.memLp_of_hasCompactSupport hg')

end ConvolutionSquare

/-! ### Uniform-continuity helpers on a topological abelian group

A topological group carries no `UniformSpace` instance, so uniform continuity of continuous
compactly supported functions (and of continuous functions on compact sets) is packaged here
in explicit ε-neighborhood form, by locally installing the right uniformity
`IsTopologicalGroup.rightUniformSpace`. -/

section UniformHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E]

/-- **Uniform continuity of continuous compactly supported functions**, ε-neighborhood form:
there is a neighborhood `W` of `1` such that `‖f (x * w) - f x‖ ≤ ε` for *all* `x : G` and all
`w ∈ W`. -/
theorem Continuous.exists_nhds_one_forall_norm_sub_le {f : G → E} (hf : Continuous f)
    (hf' : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (1 : G), ∀ (x : G), ∀ w ∈ W, ‖f (x * w) - f x‖ ≤ ε := by
  letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have huc : UniformContinuous f := hf'.uniformContinuous_of_continuous hf
  have h2 : {p : G × G | dist (f p.1) (f p.2) < ε} ∈ 𝓤 G :=
    huc (Metric.dist_mem_uniformity hε)
  rw [uniformity_eq_comap_nhds_one' G] at h2
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.mp h2
  refine ⟨V, hV, fun x w hw => ?_⟩
  have hmem : ((x, x * w) : G × G) ∈ (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' V := by
    simpa [mul_inv_cancel_comm] using hw
  have := hVsub hmem
  rw [Set.mem_setOf_eq, dist_eq_norm] at this
  rw [norm_sub_rev]
  exact this.le

/-- **Uniform continuity on a compact set**, ε-neighborhood form: for `φ` continuous and `L`
compact there is a neighborhood `W` of `1` with `‖φ (z * w) - φ z‖ ≤ ε` for all `z ∈ L` and
`w ∈ W`. -/
theorem Continuous.exists_nhds_one_forall_norm_sub_le_of_isCompact [LocallyCompactSpace G]
    {φ : G → E} (hφ : Continuous φ) {L : Set G} (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (1 : G), ∀ z ∈ L, ∀ w ∈ W, ‖φ (z * w) - φ z‖ ≤ ε := by
  letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  -- enlarge `L` by a compact neighborhood `C` of `1` so that `z * w` stays inside
  obtain ⟨C, hCcomp, hCmem⟩ := exists_compact_mem_nhds (1 : G)
  have hL' : IsCompact (L * C) := hL.mul hCcomp
  have huc : UniformContinuousOn φ (L * C) :=
    hL'.uniformContinuousOn_of_continuous hφ.continuousOn
  have h2 : {p : G × G | dist (φ p.1) (φ p.2) < ε} ∈ 𝓤 G ⊓ 𝓟 ((L * C) ×ˢ (L * C)) :=
    huc (Metric.dist_mem_uniformity hε)
  rw [Filter.mem_inf_principal] at h2
  rw [uniformity_eq_comap_nhds_one' G] at h2
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.mp h2
  refine ⟨V ∩ C, Filter.inter_mem hV hCmem, fun z hz w hw => ?_⟩
  have hz1 : z ∈ L * C := by
    have := Set.mul_mem_mul hz (mem_of_mem_nhds hCmem)
    rwa [mul_one] at this
  have hz2 : z * w ∈ L * C := Set.mul_mem_mul hz hw.2
  have hmem : ((z, z * w) : G × G) ∈
      (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' V := by
    simpa [mul_inv_cancel_comm] using hw.1
  have := hVsub hmem ⟨hz1, hz2⟩
  rw [Set.mem_setOf_eq, dist_eq_norm] at this
  rw [norm_sub_rev]
  exact this.le

end UniformHelpers

/-! ### The key bridge: from finite sums to integrals -/

section Bridge

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- A complex number that is approximated arbitrarily well by nonnegative complex numbers is
nonnegative. -/
private theorem complex_nonneg_of_forall_dist_le {z : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : ℂ, 0 ≤ w ∧ ‖z - w‖ ≤ ε) : 0 ≤ z := by
  rw [Complex.nonneg_iff]
  constructor
  · by_contra hre
    push Not at hre
    obtain ⟨w, hw0, hd⟩ := h (-z.re / 2) (by linarith)
    have hwre : 0 ≤ w.re := (Complex.nonneg_iff.mp hw0).1
    have h1 : |(z - w).re| ≤ ‖z - w‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have h2 := abs_le.mp (h1.trans hd)
    linarith [h2.1]
  · by_contra him
    have habs : 0 < |z.im| := abs_pos.mpr fun hh => him hh.symm
    obtain ⟨w, hw0, hd⟩ := h (|z.im| / 2) (by linarith)
    have hwim : 0 = w.im := (Complex.nonneg_iff.mp hw0).2
    have h1 : |(z - w).im| ≤ ‖z - w‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, ← hwim, sub_zero] at h1
    have h2 := h1.trans hd
    linarith

/-- The uniform kernel estimate for the Riemann-sum approximation: for `f` continuous with
compact support, `φ` continuous, and `δ > 0`, there is a neighborhood `W` of `1` such that the
kernel `(x, y) ↦ conj (f y) * f x * φ (y⁻¹ * x)` varies by at most `δ` when `x`, `y` range
over the `W`-translates `z • W`, `w • W` of base points `z, w ∈ tsupport f`. -/
private theorem exists_nhds_one_kernel_estimate {φ f : G → ℂ} (hφc : Continuous φ)
    (hf : Continuous f) (hf' : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W ∈ 𝓝 (1 : G), ∀ z ∈ tsupport f, ∀ w ∈ tsupport f, ∀ x ∈ z • W, ∀ y ∈ w • W,
      ‖conj (f y) * f x * φ (y⁻¹ * x) - conj (f w) * f z * φ (w⁻¹ * z)‖ ≤ δ := by
  have hK : IsCompact (tsupport f) := hf'
  have hL : IsCompact ((tsupport f)⁻¹ * tsupport f) := hK.inv.mul hK
  -- global bound for `f`, bound for `φ` on the compact set `K⁻¹ * K`
  obtain ⟨Cf₀, hCf₀⟩ := hf.bounded_above_of_compact_support hf'
  obtain ⟨Cφ₀, hCφ₀⟩ := hL.exists_bound_of_continuousOn hφc.continuousOn
  set Cf : ℝ := max Cf₀ 0 with hCfdef
  set Cφ : ℝ := max Cφ₀ 0 with hCφdef
  have hCf : ∀ u, ‖f u‖ ≤ Cf := fun u => (hCf₀ u).trans (le_max_left _ _)
  have hCφ : ∀ u ∈ (tsupport f)⁻¹ * tsupport f, ‖φ u‖ ≤ Cφ := fun u hu =>
    (hCφ₀ u hu).trans (le_max_left _ _)
  have hCf0 : 0 ≤ Cf := le_max_right _ _
  have hCφ0 : 0 ≤ Cφ := le_max_right _ _
  have hDpos : 0 < Cf * Cf + 2 * Cf * Cφ + 1 := by nlinarith
  set δ' : ℝ := δ / (Cf * Cf + 2 * Cf * Cφ + 1) with hδ'def
  have hδ' : 0 < δ' := div_pos hδ hDpos
  -- uniform continuity of `f` (globally) and of `φ` on `K⁻¹ * K`
  obtain ⟨W₁, hW₁mem, hW₁⟩ := hf.exists_nhds_one_forall_norm_sub_le hf' hδ'
  obtain ⟨W₂, hW₂mem, hW₂⟩ := hφc.exists_nhds_one_forall_norm_sub_le_of_isCompact hL hδ'
  obtain ⟨V, hVopen, hV1, hVsub⟩ := exists_open_nhds_one_mul_subset hW₂mem
  refine ⟨W₁ ∩ (V ∩ V⁻¹), Filter.inter_mem hW₁mem
    (Filter.inter_mem (hVopen.mem_nhds hV1)
      (inv_mem_nhds_one G (hVopen.mem_nhds hV1))), ?_⟩
  intro z hz w hw x hx y hy
  obtain ⟨v₁, hv₁, hv₁x⟩ := hx
  obtain ⟨v₂, hv₂, hv₂y⟩ := hy
  have hx1 : x = z * v₁ := hv₁x.symm
  have hy1 : y = w * v₂ := hv₂y.symm
  subst hx1 hy1
  -- the three elementary estimates
  have e1 : ‖f (z * v₁) - f z‖ ≤ δ' := hW₁ z v₁ hv₁.1
  have e2 : ‖f (w * v₂) - f w‖ ≤ δ' := hW₁ w v₂ hv₂.1
  have hzL : w⁻¹ * z ∈ (tsupport f)⁻¹ * tsupport f :=
    Set.mul_mem_mul (Set.inv_mem_inv.mpr hw) hz
  have hu : v₂⁻¹ * v₁ ∈ W₂ :=
    hVsub (Set.mul_mem_mul (Set.mem_inv.mp hv₂.2.2) hv₁.2.1)
  have harg : (w * v₂)⁻¹ * (z * v₁) = (w⁻¹ * z) * (v₂⁻¹ * v₁) := by
    simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
  have e3 : ‖φ ((w * v₂)⁻¹ * (z * v₁)) - φ (w⁻¹ * z)‖ ≤ δ' := by
    rw [harg]
    exact hW₂ _ hzL _ hu
  have hφb : ‖φ (w⁻¹ * z)‖ ≤ Cφ := hCφ _ hzL
  -- telescoping and the final bound
  have decomp : conj (f (w * v₂)) * f (z * v₁) * φ ((w * v₂)⁻¹ * (z * v₁)) -
      conj (f w) * f z * φ (w⁻¹ * z) =
      conj (f (w * v₂)) * f (z * v₁) * (φ ((w * v₂)⁻¹ * (z * v₁)) - φ (w⁻¹ * z)) +
        (conj (f (w * v₂)) - conj (f w)) * f (z * v₁) * φ (w⁻¹ * z) +
          conj (f w) * (f (z * v₁) - f z) * φ (w⁻¹ * z) := by
    ring
  rw [decomp]
  have b1 : ‖conj (f (w * v₂)) * f (z * v₁) * (φ ((w * v₂)⁻¹ * (z * v₁)) - φ (w⁻¹ * z))‖ ≤
      Cf * Cf * δ' := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul (hCf _) (hCf _) (norm_nonneg _) hCf0) e3 (norm_nonneg _)
      (mul_nonneg hCf0 hCf0)
  have b2 : ‖(conj (f (w * v₂)) - conj (f w)) * f (z * v₁) * φ (w⁻¹ * z)‖ ≤
      δ' * Cf * Cφ := by
    rw [norm_mul, norm_mul, ← map_sub, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul e2 (hCf _) (norm_nonneg _) hδ'.le) hφb (norm_nonneg _)
      (mul_nonneg hδ'.le hCf0)
  have b3 : ‖conj (f w) * (f (z * v₁) - f z) * φ (w⁻¹ * z)‖ ≤ Cf * δ' * Cφ := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul (hCf _) e1 (norm_nonneg _) hCf0) hφb (norm_nonneg _)
      (mul_nonneg hCf0 hδ'.le)
  have hkey : δ' * (Cf * Cf + 2 * Cf * Cφ + 1) = δ := div_mul_cancel₀ _ hDpos.ne'
  calc ‖_ + _ + _‖ ≤ _ := norm_add₃_le
    _ ≤ Cf * Cf * δ' + δ' * Cf * Cφ + Cf * δ' * Cφ := by
        exact add_le_add (add_le_add b1 b2) b3
    _ ≤ δ := by nlinarith [hδ'.le]

end Bridge

section IntegralPositivity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- **The key bridge from finite-sum positivity to integral positivity.** For a continuous
function `φ` of positive type and a continuous compactly supported `f`,

`0 ≤ ∫ x, ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ`.

The proof approximates the (compactly supported, jointly continuous) kernel uniformly by its
values at base points of a finite disjoint Borel partition of `tsupport f` subordinate to
translates of a small neighborhood of `1`; the resulting Riemann sums are exactly the finite
sums appearing in `IsPositiveType φ`. -/
theorem IsPositiveType.integral_mconv_nonneg {φ : G → ℂ} (hφ : IsPositiveType φ)
    (hφc : Continuous φ) {f : G → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f) :
    0 ≤ ∫ x, ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ := by
  classical
  -- the kernel is jointly continuous with compact support
  have hkc : Continuous (uncurry fun x y : G => conj (f y) * f x * φ (y⁻¹ * x)) :=
    ((Complex.continuous_conj.comp (hf.comp continuous_snd)).mul
      (hf.comp continuous_fst)).mul (hφc.comp (continuous_snd.inv.mul continuous_fst))
  have hksupp : HasCompactSupport (uncurry fun x y : G => conj (f y) * f x * φ (y⁻¹ * x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hf'.isCompact.prod hf'.isCompact) ?_
    rintro ⟨x, y⟩ hp
    have hp' : conj (f y) * f x * φ (y⁻¹ * x) ≠ 0 := hp
    have h1 : f x ≠ 0 := fun h0 => hp' (by simp [h0])
    have h2 : f y ≠ 0 := fun h0 => hp' (by simp [h0])
    exact ⟨subset_tsupport f (mem_support.mpr h1), subset_tsupport f (mem_support.mpr h2)⟩
  set F : G → ℂ := fun x => ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ with hFdef
  have hFint : Integrable F μ := integrable_integral_right hkc hksupp
  refine complex_nonneg_of_forall_dist_le fun ε hε => ?_
  -- the constants of the approximation
  have hK : IsCompact (tsupport f) := hf'
  have hKmeas : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  set a : ℝ := μ.real (tsupport f) with hadef
  have ha : 0 ≤ a := measureReal_nonneg
  have hεpos' : 0 < ε / ((a + 1) ^ 2) := by positivity
  obtain ⟨W, hWmem, hWest⟩ := exists_nhds_one_kernel_estimate hφc hf hf' hεpos'
  -- a finite cover of `tsupport f` by translates of `interior W`
  have hU1 : (1 : G) ∈ interior W := mem_interior_iff_mem_nhds.mpr hWmem
  have hcov : ∀ p ∈ tsupport f, p • interior W ∈ 𝓝 p := fun p _ =>
    (isOpen_interior.smul p).mem_nhds ⟨1, hU1, mul_one p⟩
  obtain ⟨t, htK, htcov⟩ := hK.elim_nhds_subcover (fun p => p • interior W) hcov
  set n := t.card with hndef
  set e : ↥t ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe t) with hedef
  set z : Fin n → G := fun i => (e.symm i : G) with hzdef
  have hzK : ∀ i, z i ∈ tsupport f := fun i => htK _ (e.symm i).2
  have hcov' : ∀ p ∈ tsupport f, ∃ i, p ∈ z i • interior W := by
    intro p hp
    have hmem := htcov hp
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨q, hq, hpq⟩ := hmem
    exact ⟨e ⟨q, hq⟩, by simpa [hzdef] using hpq⟩
  -- the disjointified Borel partition of `tsupport f`
  set A : Fin n → Set G := fun i =>
    (tsupport f ∩ z i • interior W) \ ⋃ j : Fin n, ⋃ _ : j < i, z j • interior W with hAdef
  have hzUopen : ∀ i : Fin n, IsOpen (z i • interior W) := fun i => isOpen_interior.smul _
  have hAmeas : ∀ i, MeasurableSet (A i) := fun i =>
    (hKmeas.inter (hzUopen i).measurableSet).diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hzUopen j).measurableSet)
  have hAK : ∀ i, A i ⊆ tsupport f := fun i p hp => hp.1.1
  have hAsub : ∀ i, A i ⊆ z i • W := fun i p hp =>
    Set.smul_set_mono interior_subset hp.1.2
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · refine Set.disjoint_left.mpr fun p hpi hpj => ?_
      exact hpj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h, hpi.1.2⟩⟩)
    · refine Set.disjoint_left.mpr fun p hpi hpj => ?_
      exact hpi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h, hpj.1.2⟩⟩)
  have hAUnion : ⋃ i, A i = tsupport f := by
    apply Set.Subset.antisymm (Set.iUnion_subset fun i => hAK i)
    intro p hp
    have hex : ∃ i, p ∈ z i • interior W := hcov' p hp
    set s : Finset (Fin n) := {i ∈ Finset.univ | p ∈ z i • interior W} with hsdef
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, by simp [hsdef, hi]⟩
    have hi₀mem : p ∈ z (s.min' hs) • interior W := by
      have := s.min'_mem hs
      simp only [hsdef, Finset.mem_filter] at this
      exact this.2
    refine Set.mem_iUnion.mpr ⟨s.min' hs, ⟨⟨hp, hi₀mem⟩, ?_⟩⟩
    intro hcon
    simp only [Set.mem_iUnion] at hcon
    obtain ⟨j, hji, hpj⟩ := hcon
    have hle : s.min' hs ≤ j := Finset.min'_le s j (by simp [hsdef, hpj])
    exact absurd hji (not_lt.mpr hle)
  have hμA : ∀ i, μ (A i) ≠ ∞ := fun i =>
    (lt_of_le_of_lt (measure_mono (hAK i)) hK.measure_lt_top).ne
  -- the measures of the pieces sum to the measure of the support
  have hsum_meas : ∑ i, μ.real (A i) = a := by
    have h2 : μ (tsupport f) = ∑ i, μ (A i) := by
      rw [← hAUnion, measure_iUnion hdisj hAmeas, tsum_fintype]
    calc ∑ i, μ.real (A i) = ∑ i, (μ (A i)).toReal := rfl
      _ = (∑ i, μ (A i)).toReal := (ENNReal.toReal_sum fun i _ => hμA i).symm
      _ = (μ (tsupport f)).toReal := by rw [← h2]
      _ = a := rfl
  -- the Riemann sum, nonnegative by `IsPositiveType`
  set c : Fin n → ℂ := fun i => ((μ.real (A i) : ℝ) : ℂ) * f (z i) with hcdef
  refine ⟨∑ i, ∑ j, conj (c i) * c j * φ ((z i)⁻¹ * z j), hφ n z c, ?_⟩
  -- rewrite the Riemann sum in kernel form
  have hSalt : ∑ i, ∑ j, conj (c i) * c j * φ ((z i)⁻¹ * z j) =
      ∑ i, ∑ j, ((μ.real (A i) : ℝ) : ℂ) *
        (((μ.real (A j) : ℝ) : ℂ) * (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hcdef, map_mul, Complex.conj_ofReal]
    ring
  -- decompose the integral over the partition
  have hI : ∫ x, F x ∂μ = ∑ i, ∫ x in A i, F x ∂μ := by
    have h0 : ∀ x ∉ tsupport f, F x = 0 := fun x hx => by
      have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hFdef]
      simp [hfx]
    calc ∫ x, F x ∂μ
        = ∫ x in tsupport f, F x ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ x in ⋃ i, A i, F x ∂μ := by rw [hAUnion]
      _ = ∑' i, ∫ x in A i, F x ∂μ :=
          integral_iUnion hAmeas hdisj (by rw [hAUnion]; exact hFint.integrableOn)
      _ = ∑ i, ∫ x in A i, F x ∂μ := tsum_fintype _
  -- decompose each slice integral over the partition
  have hFx : ∀ x : G, F x = ∑ j, ∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := by
    intro x
    have h0 : ∀ y ∉ tsupport f, conj (f y) * f x * φ (y⁻¹ * x) = 0 := fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
    have hxint : Integrable (fun y => conj (f y) * f x * φ (y⁻¹ * x)) μ :=
      hkc.integrable_uncurry_left hksupp x
    calc F x = ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := rfl
      _ = ∫ y in tsupport f, conj (f y) * f x * φ (y⁻¹ * x) ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ y in ⋃ j, A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := by rw [hAUnion]
      _ = ∑' j, ∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ :=
          integral_iUnion hAmeas hdisj (by rw [hAUnion]; exact hxint.integrableOn)
      _ = ∑ j, ∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := tsum_fintype _
  -- express the Riemann sum as a sum of set integrals of constants
  have hSint : ∑ i, ∑ j, conj (c i) * c j * φ ((z i)⁻¹ * z j) =
      ∑ i, ∫ _ in A i, (∑ j, ((μ.real (A j) : ℝ) : ℂ) *
        (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) ∂μ := by
    rw [hSalt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_const, Complex.real_smul, Finset.mul_sum]
  -- the per-piece error bound
  have hbound : ∀ i, ‖(∫ x in A i, F x ∂μ) -
      ∫ _ in A i, (∑ j, ((μ.real (A j) : ℝ) : ℂ) *
        (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) ∂μ‖ ≤
      ε / ((a + 1) ^ 2) * a * μ.real (A i) := by
    intro i
    rw [← integral_sub hFint.integrableOn (integrableOn_const (hμA i))]
    refine norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono (hAK i)) hK.measure_lt_top) ?_
    intro x hx
    rw [hFx x, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j, ‖(∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ) -
        ((μ.real (A j) : ℝ) : ℂ) * (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))‖ ≤
        ε / ((a + 1) ^ 2) * μ.real (A j) := by
      intro j
      have hconst : ((μ.real (A j) : ℝ) : ℂ) *
          (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i)) =
          ∫ _ in A j, conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i) ∂μ := by
        rw [setIntegral_const, Complex.real_smul]
      rw [hconst, ← integral_sub ((hkc.integrable_uncurry_left hksupp x).integrableOn)
        (integrableOn_const (hμA j))]
      refine norm_setIntegral_le_of_norm_le_const
        (lt_of_le_of_lt (measure_mono (hAK j)) hK.measure_lt_top) ?_
      intro y hy
      exact hWest (z i) (hzK i) (z j) (hzK j) x (hAsub i hx) y (hAsub j hy)
    calc ∑ j, ‖(∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ) -
          ((μ.real (A j) : ℝ) : ℂ) * (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))‖
        ≤ ∑ j, ε / ((a + 1) ^ 2) * μ.real (A j) := Finset.sum_le_sum fun j _ => hterm j
      _ = ε / ((a + 1) ^ 2) * a := by rw [← Finset.mul_sum, hsum_meas]
  -- assemble
  rw [hI, hSint, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(∫ x in A i, F x ∂μ) -
        ∫ _ in A i, (∑ j, ((μ.real (A j) : ℝ) : ℂ) *
          (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) ∂μ‖
      ≤ ∑ i, ε / ((a + 1) ^ 2) * a * μ.real (A i) := Finset.sum_le_sum fun i _ => hbound i
    _ = ε / ((a + 1) ^ 2) * a * a := by rw [← Finset.mul_sum, hsum_meas]
    _ ≤ ε := by
        have h2 : a * a ≤ (a + 1) ^ 2 := by nlinarith
        calc ε / ((a + 1) ^ 2) * a * a = ε / ((a + 1) ^ 2) * (a * a) := by ring
          _ ≤ ε / ((a + 1) ^ 2) * ((a + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 hεpos'.le
          _ = ε := div_mul_cancel₀ _ (by positivity)

/-- Corollary form of the bridge, as used by the Bochner layer: for `φ` continuous of positive
type and `f` continuous compactly supported, `0 ≤ ∫ x, ((mstar f) ⋆ f) x * φ x ∂μ`. -/
theorem IsPositiveType.integral_mconv_mstar_mul_nonneg {φ : G → ℂ} (hφ : IsPositiveType φ)
    (hφc : Continuous φ) {f : G → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f) :
    0 ≤ ∫ x, mconv μ (mstar f) f x * φ x ∂μ := by
  -- the two kernels for the iterated-integral swaps
  have hk₂c : Continuous (uncurry fun x y : G => mstar f y * f (y⁻¹ * x) * φ x) :=
    (mconv_kernel_continuous hf.mstar hf).mul (hφc.comp continuous_fst)
  have hk₂supp : HasCompactSupport (uncurry fun x y : G => mstar f y * f (y⁻¹ * x) * φ x) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf'.mstar.isCompact.mul hf'.isCompact).prod hf'.mstar.isCompact) ?_
    rintro ⟨x, y⟩ hp
    exact mconv_kernel_support_subset (left_ne_zero_of_mul hp)
  have hk₃c : Continuous (uncurry fun y x : G => conj (f y) * f x * φ (y⁻¹ * x)) :=
    ((Complex.continuous_conj.comp (hf.comp continuous_fst)).mul
      (hf.comp continuous_snd)).mul (hφc.comp (continuous_fst.inv.mul continuous_snd))
  have hk₃supp : HasCompactSupport (uncurry fun y x : G => conj (f y) * f x * φ (y⁻¹ * x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hf'.isCompact.prod hf'.isCompact) ?_
    rintro ⟨y, x⟩ hp
    have hp' : conj (f y) * f x * φ (y⁻¹ * x) ≠ 0 := hp
    have h1 : f y ≠ 0 := fun h0 => hp' (by simp [h0])
    have h2 : f x ≠ 0 := fun h0 => hp' (by simp [h0])
    exact ⟨subset_tsupport f (mem_support.mpr h1), subset_tsupport f (mem_support.mpr h2)⟩
  calc (0 : ℂ)
      ≤ ∫ x, ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ :=
        hφ.integral_mconv_nonneg μ hφc hf hf'
    _ = ∫ y, ∫ x, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ :=
        (integral_integral_swap_of_hasCompactSupport hk₃c hk₃supp).symm
    _ = ∫ y, ∫ x, conj (f y) * f (y * x) * φ (y⁻¹ * (y * x)) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact (integral_mul_left_eq_self (fun x => conj (f y) * f x * φ (y⁻¹ * x)) y).symm
    _ = ∫ y, ∫ x, mstar f y⁻¹ * f ((y⁻¹)⁻¹ * x) * φ x ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        rw [mstar_apply, inv_inv, inv_mul_cancel_left]
    _ = ∫ y, ∫ x, mstar f y * f (y⁻¹ * x) * φ x ∂μ ∂μ :=
        integral_inv_eq_self (fun y => ∫ x, mstar f y * f (y⁻¹ * x) * φ x ∂μ) μ
    _ = ∫ x, ∫ y, mstar f y * f (y⁻¹ * x) * φ x ∂μ ∂μ :=
        (integral_integral_swap_of_hasCompactSupport hk₂c hk₂supp).symm
    _ = ∫ x, mconv μ (mstar f) f x * φ x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact integral_mul_const (φ x) _

end IntegralPositivity

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# `L¹` functions are determined by testing against `C_c`

This file fills a gap in Mathlib (general-purpose material with no project-specific content)
and is a candidate for upstreaming; see `UPSTREAMING.md` for the audit and target locations.

Let `X` be a locally compact Hausdorff space equipped with a regular Borel measure `μ`.
This file proves that an integrable function `u : X → ℂ` is determined, up to a.e.
equality, by the integrals `∫ x, u x * φ x ∂μ` against continuous compactly supported
test functions `φ`.

## Main results

* `exists_hasCompactSupport_integral_norm_sub_le`: continuous compactly supported functions
  are dense in `L¹(μ)`.  This is a variant of
  `MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le` that replaces the
  `NormalSpace` hypothesis (which fails for general locally compact Hausdorff spaces) by
  `T2Space` + `LocallyCompactSpace`, using the locally compact version of Urysohn's lemma.
* `norm_L1_le_of_forall_integral_le`: if `‖∫ x, u x * φ x ∂μ‖ ≤ C` for every test function
  `φ` with `‖φ‖ ≤ 1`, then `∫ x, ‖u x‖ ∂μ ≤ C`.
* `ae_eq_zero_of_forall_integral_mul_eq_zero`: if `∫ x, u x * φ x ∂μ = 0` for every test
  function `φ`, then `u = 0` a.e.

The proof of `norm_L1_le_of_forall_integral_le` is elementary: approximate `u` in `L¹` by a
continuous compactly supported `v`, then test against `φ := conj v / max ‖v‖ δ` and let
`δ → 0`.  No `L¹`–`L∞` duality is used.
-/


open MeasureTheory Filter Set Function Topology ComplexConjugate
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]

/-- Auxiliary approximation step: on a locally compact Hausdorff space with a regular
measure, the (scaled) indicator function of a measurable set of finite measure can be
approximated in `L¹` by continuous compactly supported functions.  This replaces the
`NormalSpace` Urysohn argument of `MeasureTheory.exists_continuous_eLpNorm_sub_le_of_closed`
by the locally compact Urysohn lemma. -/
theorem exists_continuous_eLpNorm_indicator_sub_le (c : ℂ) {s : Set X}
    (hs : MeasurableSet s) (hsμ : μ s < ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ g : X → ℂ, eLpNorm (g - s.indicator fun _ => c) 1 μ ≤ δ ∧
      Continuous g ∧ HasCompactSupport g := by
  obtain ⟨δ₂, δ₂pos, hδ₂⟩ := exists_Lp_half ℂ μ 1 hδ
  obtain ⟨η, ηpos, hη⟩ := exists_eLpNorm_indicator_le ENNReal.one_ne_top c δ₂pos.ne'
  have hη' : (η : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ηpos.ne'
  -- a compact set `k ⊆ s` catching all of `s` but a set of measure `< η`
  obtain ⟨k, hks, hk_comp, hμsk⟩ := hs.exists_isCompact_sdiff_lt hsμ.ne hη'
  have hk_meas : MeasurableSet k := hk_comp.isClosed.measurableSet
  -- an open set `U ⊇ k` exceeding `k` by a set of measure `< η`
  obtain ⟨U, hkU, hU_open, -, hμUk⟩ :=
    hk_meas.exists_isOpen_sdiff_lt ((measure_mono hks).trans_lt hsμ).ne hη'
  -- Urysohn for locally compact spaces: `f = 1` on `k`, `f = 0` outside `U`
  obtain ⟨f, hf1, hf0, hf_supp, hf_icc⟩ :=
    exists_continuous_one_zero_of_isCompact hk_comp hU_open.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hkU)
  have hg_cont : Continuous fun x => f x • c := (map_continuous f).smul continuous_const
  have hg_supp : HasCompactSupport fun x => f x • c := by
    refine hf_supp.mono fun x hx => ?_
    simp only [Function.mem_support] at hx ⊢
    intro hfx
    exact hx (by rw [hfx, zero_smul])
  refine ⟨fun x => f x • c, ?_, hg_cont, hg_supp⟩
  -- the error is supported in `(U \ k) ∪ (s \ k)`, both of measure `< η`
  have hA : eLpNorm ((fun x => f x • c) - k.indicator fun _ => c) 1 μ
      ≤ eLpNorm ((U \ k).indicator fun _ => c) 1 μ := by
    refine eLpNorm_mono fun x => ?_
    simp only [Pi.sub_apply]
    by_cases hxk : x ∈ k
    · simp [Set.indicator_of_mem hxk, hf1 hxk, norm_nonneg]
    · by_cases hxU : x ∈ U
      · simp only [Set.indicator_of_notMem hxk, sub_zero,
          Set.indicator_of_mem (show x ∈ U \ k from ⟨hxU, hxk⟩), norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg c) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_icc x).1]
        exact (hf_icc x).2
      · have hfx : f x = 0 := hf0 hxU
        simp [Set.indicator_of_notMem hxk,
          Set.indicator_of_notMem (fun h : x ∈ U \ k => hxU h.1), hfx]
  have hB : eLpNorm ((k.indicator fun _ => c) - s.indicator fun _ => c) 1 μ
      ≤ eLpNorm ((s \ k).indicator fun _ => c) 1 μ := by
    refine eLpNorm_mono fun x => ?_
    simp only [Pi.sub_apply]
    by_cases hxk : x ∈ k
    · simp [Set.indicator_of_mem hxk, Set.indicator_of_mem (hks hxk), norm_nonneg]
    · by_cases hxs : x ∈ s
      · simp only [Set.indicator_of_notMem hxk, Set.indicator_of_mem hxs,
          Set.indicator_of_mem (show x ∈ s \ k from ⟨hxs, hxk⟩), zero_sub, norm_neg]
        exact le_rfl
      · simp [Set.indicator_of_notMem hxk, Set.indicator_of_notMem hxs,
          Set.indicator_of_notMem (fun h : x ∈ s \ k => hxs h.1)]
  have hA_meas : AEStronglyMeasurable ((fun x => f x • c) - k.indicator fun _ => c) μ :=
    hg_cont.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hk_meas)
  have hB_meas : AEStronglyMeasurable
      ((k.indicator fun _ => c) - s.indicator fun _ => c) μ :=
    (aestronglyMeasurable_const.indicator hk_meas).sub
      (aestronglyMeasurable_const.indicator hs)
  have hcomb := hδ₂ _ _ hA_meas hB_meas (hA.trans (hη _ hμUk.le)) (hB.trans (hη _ hμsk.le))
  rw [sub_add_sub_cancel] at hcomb
  exact hcomb.le

/-- **Density of `C_c` in `L¹`** on a locally compact Hausdorff space with a regular
measure: an integrable function can be approximated in `L¹` by continuous compactly
supported functions.  Variant of
`MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le` without the
`NormalSpace` assumption. -/
theorem exists_hasCompactSupport_integral_norm_sub_le {u : X → ℂ} (hu : Integrable u μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X → ℂ, Continuous v ∧ HasCompactSupport v ∧ Integrable v μ ∧
      ∫ x, ‖u x - v x‖ ∂μ ≤ ε := by
  have h0P : ∀ (c : ℂ) (s : Set X), MeasurableSet s → μ s < ∞ → ∀ (δ : ℝ≥0∞), δ ≠ 0 →
      ∃ g : X → ℂ, eLpNorm (g - s.indicator fun _ => c) 1 μ ≤ δ ∧
        Continuous g ∧ HasCompactSupport g :=
    fun c s hs hsμ δ hδ => exists_continuous_eLpNorm_indicator_sub_le c hs hsμ hδ
  have h1P : ∀ f g : X → ℂ, Continuous f ∧ HasCompactSupport f →
      Continuous g ∧ HasCompactSupport g →
      Continuous (f + g) ∧ HasCompactSupport (f + g) :=
    fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  have h2P : ∀ f : X → ℂ, Continuous f ∧ HasCompactSupport f →
      AEStronglyMeasurable f μ := fun f hf => hf.1.aestronglyMeasurable
  have hu1 : MemLp u 1 μ := memLp_one_iff_integrable.2 hu
  obtain ⟨v, hv_norm, hv_cont, hv_supp⟩ :=
    hu1.induction_dense ENNReal.one_ne_top
      (fun g => Continuous g ∧ HasCompactSupport g) h0P h1P h2P
      (ENNReal.ofReal_pos.2 hε).ne'
  have hv_int : Integrable v μ := hv_cont.integrable_of_hasCompactSupport hv_supp
  refine ⟨v, hv_cont, hv_supp, hv_int, ?_⟩
  have hsub : Integrable (fun x => u x - v x) μ := hu.sub' hv_int
  rw [integral_norm_eq_lintegral_enorm hsub.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  have heq : eLpNorm (u - v) 1 μ = ∫⁻ x, ‖u x - v x‖ₑ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [Pi.sub_apply]
  rw [← heq]
  exact hv_norm

/-- If an integrable function `u` satisfies `‖∫ x, u x * φ x ∂μ‖ ≤ C` for every continuous
compactly supported `φ` with `‖φ‖ ≤ 1`, then `∫ x, ‖u x‖ ∂μ ≤ C`.

The hypothesis `hC` is not needed by the proof (it already follows from `h` applied to
`φ = 0`), but is kept for convenience of callers. -/
theorem norm_L1_le_of_forall_integral_le {u : X → ℂ} (hu : Integrable u μ) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ φ : X → ℂ, Continuous φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
      ‖∫ x, u x * φ x ∂μ‖ ≤ C) :
    ∫ x, ‖u x‖ ∂μ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v, hv_cont, hv_supp, hv_int, hv_close⟩ :=
    exists_hasCompactSupport_integral_norm_sub_le hu (half_pos hε)
  have hts_meas : MeasurableSet (tsupport v) := (isClosed_tsupport v).measurableSet
  have hind_int : Integrable ((tsupport v).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_indicator_iff hts_meas).2
      (integrableOn_const (IsCompact.measure_lt_top hv_supp).ne)
  have hind_eq : ∫ x, (tsupport v).indicator (fun _ => (1 : ℝ)) x ∂μ
      = μ.real (tsupport v) := by
    rw [integral_indicator_const (1 : ℝ) hts_meas, smul_eq_mul, mul_one]
  -- key estimate: the `L¹`-norm of the approximant `v` is at most `ε / 2 + C`
  have key : ∫ x, ‖v x‖ ∂μ ≤ ε / 2 + C := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hM0 : (0 : ℝ) ≤ μ.real (tsupport v) := measureReal_nonneg
    have hM1 : (0 : ℝ) < μ.real (tsupport v) + 1 := by linarith
    set δ : ℝ := η / (μ.real (tsupport v) + 1) with hδdef
    have hδ_pos : 0 < δ := div_pos hη hM1
    have hδM : δ * μ.real (tsupport v) ≤ η := by
      rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hM1]
      exact mul_le_mul_of_nonneg_left (by linarith) hη.le
    -- the test function `φ = conj v / max ‖v‖ δ`
    set φ : X → ℂ := fun y => conj (v y) / Complex.ofReal (max ‖v y‖ δ) with hφdef
    have hmax_pos : ∀ y : X, (0 : ℝ) < max ‖v y‖ δ := fun y => lt_max_of_lt_right hδ_pos
    have hφ_cont : Continuous φ := by
      rw [hφdef]
      refine Continuous.div (Complex.continuous_conj.comp hv_cont)
        (Complex.continuous_ofReal.comp (hv_cont.norm.max continuous_const)) fun y => ?_
      exact Complex.ofReal_ne_zero.mpr (hmax_pos y).ne'
    have hφ_bd : ∀ y, ‖φ y‖ ≤ 1 := by
      intro y
      simp only [hφdef]
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hmax_pos y)]
      exact div_le_one_of_le₀ (le_max_left _ _) (hmax_pos y).le
    have hφ_supp : HasCompactSupport φ := by
      refine hv_supp.mono fun y hy => ?_
      simp only [Function.mem_support] at hy ⊢
      intro hvy
      refine hy ?_
      simp only [hφdef]
      rw [hvy, map_zero, zero_div]
    have hφ_val : ∀ y, v y * φ y = Complex.ofReal (‖v y‖ ^ 2 / max ‖v y‖ δ) := by
      intro y
      simp only [hφdef]
      rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    have hφ_meas : AEStronglyMeasurable φ μ := hφ_cont.aestronglyMeasurable
    have hvφ_int : Integrable (fun y => v y * φ y) μ :=
      hv_int.mul_bdd hφ_meas (Eventually.of_forall hφ_bd)
    have huφ_int : Integrable (fun y => u y * φ y) μ :=
      hu.mul_bdd hφ_meas (Eventually.of_forall hφ_bd)
    have hsub_int : Integrable (fun y => (v y - u y) * φ y) μ :=
      (hv_int.sub' hu).mul_bdd hφ_meas (Eventually.of_forall hφ_bd)
    have h1 : Integrable (fun y => (v y * φ y).re) μ := hvφ_int.re
    have h2 : Integrable
        (fun y => δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y) μ :=
      hind_int.const_mul δ
    -- pointwise: `‖v‖ ≤ Re (v * φ) + δ · 1_{tsupport v}`
    have hpoint : ∀ y, ‖v y‖ ≤ (v y * φ y).re
        + δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ tsupport v
      · simp only [Set.indicator_of_mem hy, mul_one, hφ_val y, Complex.ofReal_re]
        rcases le_or_gt δ ‖v y‖ with hcase | hcase
        · have hne : ‖v y‖ ≠ 0 := (hδ_pos.trans_le hcase).ne'
          rw [max_eq_left hcase, sq, mul_div_assoc, div_self hne, mul_one]
          linarith
        · have hq : (0 : ℝ) ≤ ‖v y‖ ^ 2 / max ‖v y‖ δ := by positivity
          linarith
      · simp [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
    have hre_int : ∫ y, (v y * φ y).re ∂μ = (∫ y, v y * φ y ∂μ).re := by
      simp_rw [← RCLike.re_to_complex]
      exact integral_re hvφ_int
    -- `‖∫ v φ‖ ≤ ε / 2 + C` by comparison with `u`
    have hsplit : ∫ y, v y * φ y ∂μ
        = ∫ y, (v y - u y) * φ y ∂μ + ∫ y, u y * φ y ∂μ := by
      rw [← integral_add hsub_int huφ_int]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have hvφ_le : ‖∫ y, v y * φ y ∂μ‖ ≤ ε / 2 + C := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ (h φ hφ_cont hφ_supp hφ_bd))
      calc ‖∫ y, (v y - u y) * φ y ∂μ‖ ≤ ∫ y, ‖u y - v y‖ ∂μ := by
            refine norm_integral_le_of_norm_le (hu.sub' hv_int).norm
              (Eventually.of_forall fun y => ?_)
            rw [norm_mul, norm_sub_rev]
            exact mul_le_of_le_one_right (norm_nonneg _) (hφ_bd y)
        _ ≤ ε / 2 := hv_close
    calc ∫ y, ‖v y‖ ∂μ
        ≤ ∫ y, ((v y * φ y).re
            + δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y) ∂μ :=
          integral_mono hv_int.norm (h1.add h2) hpoint
      _ = ∫ y, (v y * φ y).re ∂μ
            + ∫ y, δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y ∂μ :=
          integral_add h1 h2
      _ = (∫ y, v y * φ y ∂μ).re + δ * μ.real (tsupport v) := by
          rw [hre_int, integral_const_mul, hind_eq]
      _ ≤ ‖∫ y, v y * φ y ∂μ‖ + δ * μ.real (tsupport v) :=
          add_le_add (RCLike.re_le_norm (∫ y, v y * φ y ∂μ)) le_rfl
      _ ≤ (ε / 2 + C) + δ * μ.real (tsupport v) := add_le_add hvφ_le le_rfl
      _ ≤ ε / 2 + C + η := by linarith
  calc ∫ x, ‖u x‖ ∂μ
      ≤ ∫ x, (‖u x - v x‖ + ‖v x‖) ∂μ :=
        integral_mono hu.norm ((hu.sub' hv_int).norm.add hv_int.norm) fun x => by
          calc ‖u x‖ = ‖u x - v x + v x‖ := by rw [sub_add_cancel]
            _ ≤ ‖u x - v x‖ + ‖v x‖ := norm_add_le _ _
    _ = ∫ x, ‖u x - v x‖ ∂μ + ∫ x, ‖v x‖ ∂μ :=
        integral_add (hu.sub' hv_int).norm hv_int.norm
    _ ≤ ε / 2 + (ε / 2 + C) := add_le_add hv_close key
    _ = C + ε := by ring

/-- **`L¹` functions are determined by testing against `C_c`**: if an integrable function
`u` satisfies `∫ x, u x * φ x ∂μ = 0` for every continuous compactly supported `φ`, then
`u = 0` almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero {u : X → ℂ} (hu : Integrable u μ)
    (h : ∀ φ : X → ℂ, Continuous φ → HasCompactSupport φ → ∫ x, u x * φ x ∂μ = 0) :
    u =ᵐ[μ] 0 := by
  have h0 : ∫ x, ‖u x‖ ∂μ ≤ 0 :=
    norm_L1_le_of_forall_integral_le hu le_rfl fun φ hφc hφs _ => by
      simp [h φ hφc hφs]
  have h1 : (fun x => ‖u x‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (u x)) hu.norm).1
      (le_antisymm h0 (integral_nonneg fun x => norm_nonneg _))
  filter_upwards [h1] with x hx
  simpa using hx

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# The convolution Banach algebra `L¹(G)`

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
equips (a type synonym of) `Lp ℂ 1 μ` with the structure of a commutative non-unital Banach
`*`-algebra whose multiplication is the **density extension** of the convolution of continuous
compactly supported functions.  No product measures or product σ-algebras appear anywhere:
convolution is only ever computed pointwise on `C_c × C_c` (where `Pontryagin.Mathlib.CcFubini`
provides the iterated-integral manipulations) and then extended to all of `L¹` by bilinear
continuity along the dense subspace of `C_c` classes.

## Main definitions

* `ccSubmodule μ`: the subspace of `Lp ℂ 1 μ` of classes with a continuous compactly
  supported representative, with `dense_ccSubmodule`;
* `toLpCc μ f hfc hfs`: the `L¹` class of a continuous compactly supported function;
* `mulCLM μ : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ`: convolution as a continuous bilinear
  map, obtained by extending `C_c` convolution twice along the dense inclusion
  (`ContinuousLinearMap.extend`);
* `L1star μ : Lp ℂ 1 μ → Lp ℂ 1 μ`: the isometric involution induced by
  `mstar f x = conj (f x⁻¹)`;
* `L1G μ`: a type synonym for `Lp ℂ 1 μ` carrying the instances
  `NonUnitalNormedCommRing`, `NormedSpace ℂ`, `IsScalarTower ℂ`, `SMulCommClass ℂ`,
  `StarRing`, `StarModule ℂ`, `NormedStarGroup`, `CompleteSpace`;
  conversions `L1G.ofLp` / `L1G.toLp` are the identity.

## Main results

* `mulCLM_toLpCc`: on `C_c` classes the multiplication is pointwise convolution:
  `mulCLM μ (toLpCc μ f _ _) (toLpCc μ g _ _) = toLpCc μ (mconv μ f g) _ _`;
* `norm_mulCLM_apply_le : ‖mulCLM μ F K‖ ≤ ‖F‖ * ‖K‖`;
* `mulCLM_comm`, `mulCLM_assoc`, `L1star_mulCLM`: the algebra laws, proved on `C_c` triples
  and extended by density and continuity;
* `L1G.norm_star : ‖star F‖ = ‖F‖`;
* `exists_bump_mconv_close`: the `C_c`-level approximate identity: for every continuous
  compactly supported `v` and `ε > 0` there is a neighborhood `U` of `1` such that every
  nonnegative normalized bump supported in `U` satisfies `∫ ‖(h ⋆ v) x - v x‖ ∂μ ≤ ε`;
* `L1G.exists_bump_mul_close`: the `L¹`-level approximate identity, together with
  `L1G.norm_bump : ‖L1G.bump μ h hc hs‖ = 1` for normalized bumps.
-/


open Function MeasureTheory Set Topology Filter
open scoped ENNReal NNReal Pointwise ComplexConjugate

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used pervasively to cross the definitional equality between the type synonym
-- `L1G μ` and `Lp ℂ 1 μ`, and to beta-reduce integrands.

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-! ### Bilinearity of convolution of continuous compactly supported functions -/

section CcBilinear

variable {f g k : G → ℂ}

/-- For `f` continuous compactly supported and `g` continuous, the convolution integrand
`y ↦ f y * g (y⁻¹ * x)` is integrable. -/
theorem integrable_mconv_integrand (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (x : G) : Integrable (fun y => f y * g (y⁻¹ * x)) μ := by
  have hc : Continuous fun y => f y * g (y⁻¹ * x) :=
    hf.mul (hg.comp (continuous_inv.mul continuous_const))
  exact hc.integrable_of_hasCompactSupport hf'.mul_right

theorem mconv_add_left (hf : Continuous f) (hf' : HasCompactSupport f)
    (hk : Continuous k) (hk' : HasCompactSupport k) (hg : Continuous g) :
    mconv μ (f + k) g = mconv μ f g + mconv μ k g := by
  funext x
  calc mconv μ (f + k) g x
      = ∫ y, (f y * g (y⁻¹ * x) + k y * g (y⁻¹ * x)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [add_mul]
    _ = mconv μ f g x + mconv μ k g x :=
        integral_add (integrable_mconv_integrand μ hf hf' hg x)
          (integrable_mconv_integrand μ hk hk' hg x)
    _ = (mconv μ f g + mconv μ k g) x := rfl

theorem mconv_smul_left (c : ℂ) (f g : G → ℂ) :
    mconv μ (c • f) g = c • mconv μ f g := by
  funext x
  calc mconv μ (c • f) g x
      = ∫ y, c * (f y * g (y⁻¹ * x)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_assoc]
    _ = c * mconv μ f g x := integral_const_mul c _
    _ = (c • mconv μ f g) x := rfl

theorem mconv_add_right (hf : Continuous f) (hg : Continuous g) (hg' : HasCompactSupport g)
    (hk : Continuous k) (hk' : HasCompactSupport k) :
    mconv μ f (g + k) = mconv μ f g + mconv μ f k := by
  rw [mconv_comm μ f (g + k), mconv_comm μ f g, mconv_comm μ f k]
  exact mconv_add_left μ hg hg' hk hk' hf

theorem mconv_smul_right (c : ℂ) (f g : G → ℂ) :
    mconv μ f (c • g) = c • mconv μ f g := by
  rw [mconv_comm μ f (c • g), mconv_comm μ f g]
  exact mconv_smul_left μ c g f

end CcBilinear

/-! ### The `C_c` classes inside `L¹` -/

section CcClasses

theorem memLp_one_of_cc {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    MemLp f 1 μ :=
  memLp_one_iff_integrable.mpr (hfc.integrable_of_hasCompactSupport hfs)

/-- The `L¹` class of a continuous compactly supported function. -/
def toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) : Lp ℂ 1 μ :=
  (memLp_one_of_cc μ hfc hfs).toLp f

theorem coeFn_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ⇑(toLpCc μ f hfc hfs) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

theorem toLpCc_congr {f g : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) (h : f = g) :
    toLpCc μ f hfc hfs = toLpCc μ g hgc hgs := by
  subst h; rfl

/-- The `L¹` norm of a `C_c` class is the integral of the norm. -/
theorem norm_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ‖toLpCc μ f hfc hfs‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCc μ f hfc hfs] with x hx
  rw [hx]

/-- The `L¹` norm of a difference, as an integral. -/
theorem norm_sub_eq_integral (F K : Lp ℂ 1 μ) : ‖F - K‖ = ∫ x, ‖F x - K x‖ ∂μ := by
  simpa only [dist_eq_norm] using L1.dist_eq_integral_dist F K

/-- The subspace of `L¹` classes possessing a continuous compactly supported
representative. -/
def ccSubmodule : Submodule ℂ (Lp ℂ 1 μ) where
  carrier := {F | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f}
  add_mem' := by
    rintro F K ⟨f, hfc, hfs, hf⟩ ⟨k, hkc, hks, hk⟩
    exact ⟨f + k, hfc.add hkc, hfs.add hks, (Lp.coeFn_add F K).trans (hf.add hk)⟩
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, Lp.coeFn_zero ℂ 1 μ⟩
  smul_mem' := by
    rintro c F ⟨f, hfc, hfs, hf⟩
    exact ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f),
      (Lp.coeFn_smul c F).trans (hf.const_smul c)⟩

theorem mem_ccSubmodule_iff {F : Lp ℂ 1 μ} :
    F ∈ ccSubmodule μ ↔
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f :=
  Iff.rfl

theorem toLpCc_mem_ccSubmodule (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) : toLpCc μ f hfc hfs ∈ ccSubmodule μ :=
  ⟨f, hfc, hfs, coeFn_toLpCc μ f hfc hfs⟩

/-- **Density of the `C_c` classes in `L¹`.** -/
theorem dense_ccSubmodule : Dense (ccSubmodule μ : Set (Lp ℂ 1 μ)) := by
  rw [Metric.dense_iff]
  intro F r hr
  obtain ⟨v, hvc, hvs, -, hv⟩ := exists_hasCompactSupport_integral_norm_sub_le
    (memLp_one_iff_integrable.mp (Lp.memLp F)) (half_pos hr)
  have hnorm : ‖F - toLpCc μ v hvc hvs‖ ≤ r / 2 := by
    rw [norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
    filter_upwards [coeFn_toLpCc μ v hvc hvs] with x hx
    rw [hx]
  refine ⟨toLpCc μ v hvc hvs, Metric.mem_ball.mpr ?_, toLpCc_mem_ccSubmodule μ v hvc hvs⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt hnorm (half_lt_self hr)

theorem denseRange_ccSubtypeL : DenseRange ⇑(ccSubmodule μ).subtypeL :=
  (dense_ccSubmodule μ).denseRange_val

theorem isUniformInducing_ccSubtypeL : IsUniformInducing ⇑(ccSubmodule μ).subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

/-- A workhorse: two continuous functions on `L¹` agreeing on all `C_c` classes are equal. -/
theorem funext_of_dense {X : Type*} [TopologicalSpace X] [T2Space X]
    (T S : Lp ℂ 1 μ → X) (hT : Continuous T) (hS : Continuous S)
    (h : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      T (toLpCc μ f hfc hfs) = S (toLpCc μ f hfc hfs)) (F : Lp ℂ 1 μ) :
    T F = S F := by
  have hTS : T = S := by
    refine Continuous.ext_on (dense_ccSubmodule μ) hT hS ?_
    intro F₀ hF₀
    obtain ⟨f, hfc, hfs, hf⟩ := (mem_ccSubmodule_iff μ).mp hF₀
    have hrw : F₀ = toLpCc μ f hfc hfs := Lp.ext (hf.trans (coeFn_toLpCc μ f hfc hfs).symm)
    rw [hrw]
    exact h f hfc hfs
  rw [hTS]

end CcClasses

/-! ### Convolution as a bilinear map on the `C_c` subspace -/

local instance ccSubmoduleNormedAddCommGroup :
    NormedAddCommGroup (ccSubmodule μ) := (ccSubmodule μ).normedAddCommGroup

local instance ccSubmoduleComplexNormedSpace :
    NormedSpace ℂ (ccSubmodule μ) := (ccSubmodule μ).normedSpace

local instance ccOpNormedAddCommGroup :
    NormedAddCommGroup (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance ccOpComplexNormedSpace :
    NormedSpace ℂ (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) :=
  ContinuousLinearMap.toNormedSpace

section CcMul

private theorem ccSubmodule_mem_def (F : ccSubmodule μ) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] f :=
  F.2

/-- A choice of continuous compactly supported representative for an element of
`ccSubmodule μ`. -/
private def ccRep (F : ccSubmodule μ) : G → ℂ :=
  (ccSubmodule_mem_def μ F).choose

private theorem ccRep_continuous (F : ccSubmodule μ) : Continuous (ccRep μ F) :=
  (ccSubmodule_mem_def μ F).choose_spec.1

private theorem ccRep_hasCompactSupport (F : ccSubmodule μ) : HasCompactSupport (ccRep μ F) :=
  (ccSubmodule_mem_def μ F).choose_spec.2.1

private theorem coeFn_ccRep (F : ccSubmodule μ) : ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] ccRep μ F :=
  (ccSubmodule_mem_def μ F).choose_spec.2.2

private theorem ccRep_add (F K : ccSubmodule μ) :
    ccRep μ (F + K) =ᵐ[μ] ccRep μ F + ccRep μ K :=
  (coeFn_ccRep μ (F + K)).symm.trans
    ((Lp.coeFn_add (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ)).trans
      ((coeFn_ccRep μ F).add (coeFn_ccRep μ K)))

private theorem ccRep_smul (c : ℂ) (F : ccSubmodule μ) :
    ccRep μ (c • F) =ᵐ[μ] c • ccRep μ F :=
  (coeFn_ccRep μ (c • F)).symm.trans
    ((Lp.coeFn_smul c (F : Lp ℂ 1 μ)).trans ((coeFn_ccRep μ F).const_smul c))

/-- Convolution of two elements of the `C_c` subspace, as an element of `L¹`. -/
def ccMul (F K : ccSubmodule μ) : Lp ℂ 1 μ :=
  toLpCc μ (mconv μ (ccRep μ F) (ccRep μ K))
    ((ccRep_continuous μ F).mconv μ (ccRep_hasCompactSupport μ F)
      (ccRep_continuous μ K) (ccRep_hasCompactSupport μ K))
    ((ccRep_hasCompactSupport μ F).mconv μ (ccRep_hasCompactSupport μ K))

theorem coeFn_ccMul (F K : ccSubmodule μ) :
    ⇑(ccMul μ F K) =ᵐ[μ] mconv μ (ccRep μ F) (ccRep μ K) :=
  coeFn_toLpCc μ _ _ _

/-- `ccMul` only depends on (arbitrary continuous compactly supported) representatives. -/
theorem ccMul_eq_toLpCc {F K : ccSubmodule μ} {f k : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hkc : Continuous k) (hks : HasCompactSupport k)
    (hf : ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] f) (hk : ⇑(K : Lp ℂ 1 μ) =ᵐ[μ] k) :
    ccMul μ F K = toLpCc μ (mconv μ f k) (hfc.mconv μ hfs hkc hks) (hfs.mconv μ hks) := by
  have h : mconv μ (ccRep μ F) (ccRep μ K) = mconv μ f k :=
    mconv_congr_ae μ ((coeFn_ccRep μ F).symm.trans hf) ((coeFn_ccRep μ K).symm.trans hk)
  refine Lp.ext ((coeFn_ccMul μ F K).trans ?_)
  rw [h]
  exact (coeFn_toLpCc μ _ _ _).symm

theorem ccMul_add_left (F F' K : ccSubmodule μ) :
    ccMul μ (F + F') K = ccMul μ F K + ccMul μ F' K := by
  have h : mconv μ (ccRep μ (F + F')) (ccRep μ K)
      = mconv μ (ccRep μ F) (ccRep μ K) + mconv μ (ccRep μ F') (ccRep μ K) := by
    rw [mconv_congr_ae μ (ccRep_add μ F F') (Filter.EventuallyEq.refl _ _)]
    exact mconv_add_left μ (ccRep_continuous μ F) (ccRep_hasCompactSupport μ F)
      (ccRep_continuous μ F') (ccRep_hasCompactSupport μ F') (ccRep_continuous μ K)
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ (F + F') K,
    Lp.coeFn_add (ccMul μ F K) (ccMul μ F' K), coeFn_ccMul μ F K, coeFn_ccMul μ F' K]
    with x h1 h2 h3 h4
  rw [h1, h, h2, Pi.add_apply, Pi.add_apply, h3, h4]

theorem ccMul_smul_left (c : ℂ) (F K : ccSubmodule μ) :
    ccMul μ (c • F) K = c • ccMul μ F K := by
  have h : mconv μ (ccRep μ (c • F)) (ccRep μ K)
      = c • mconv μ (ccRep μ F) (ccRep μ K) := by
    rw [mconv_congr_ae μ (ccRep_smul μ c F) (Filter.EventuallyEq.refl _ _)]
    exact mconv_smul_left μ c _ _
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ (c • F) K, Lp.coeFn_smul c (ccMul μ F K), coeFn_ccMul μ F K]
    with x h1 h2 h3
  rw [h1, h, h2, Pi.smul_apply, Pi.smul_apply, h3]

theorem ccMul_add_right (F K K' : ccSubmodule μ) :
    ccMul μ F (K + K') = ccMul μ F K + ccMul μ F K' := by
  have h : mconv μ (ccRep μ F) (ccRep μ (K + K'))
      = mconv μ (ccRep μ F) (ccRep μ K) + mconv μ (ccRep μ F) (ccRep μ K') := by
    rw [mconv_congr_ae μ (Filter.EventuallyEq.refl _ _) (ccRep_add μ K K')]
    exact mconv_add_right μ (ccRep_continuous μ F) (ccRep_continuous μ K)
      (ccRep_hasCompactSupport μ K) (ccRep_continuous μ K') (ccRep_hasCompactSupport μ K')
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ F (K + K'),
    Lp.coeFn_add (ccMul μ F K) (ccMul μ F K'), coeFn_ccMul μ F K, coeFn_ccMul μ F K']
    with x h1 h2 h3 h4
  rw [h1, h, h2, Pi.add_apply, Pi.add_apply, h3, h4]

theorem ccMul_smul_right (c : ℂ) (F K : ccSubmodule μ) :
    ccMul μ F (c • K) = c • ccMul μ F K := by
  have h : mconv μ (ccRep μ F) (ccRep μ (c • K))
      = c • mconv μ (ccRep μ F) (ccRep μ K) := by
    rw [mconv_congr_ae μ (Filter.EventuallyEq.refl _ _) (ccRep_smul μ c K)]
    exact mconv_smul_right μ c _ _
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ F (c • K), Lp.coeFn_smul c (ccMul μ F K), coeFn_ccMul μ F K]
    with x h1 h2 h3
  rw [h1, h, h2, Pi.smul_apply, Pi.smul_apply, h3]

/-- The fundamental `L¹` bound `‖F ⋆ K‖₁ ≤ ‖F‖₁ * ‖K‖₁` on the `C_c` subspace. -/
theorem norm_ccMul_le (F K : ccSubmodule μ) : ‖ccMul μ F K‖ ≤ ‖F‖ * ‖K‖ := by
  have h1 : ‖ccMul μ F K‖ = ∫ x, ‖mconv μ (ccRep μ F) (ccRep μ K) x‖ ∂μ :=
    norm_toLpCc μ _ _ _
  have h2 : ‖F‖ = ∫ x, ‖ccRep μ F x‖ ∂μ := by
    rw [Submodule.coe_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ccRep μ F] with x hx
    rw [hx]
  have h3 : ‖K‖ = ∫ x, ‖ccRep μ K x‖ ∂μ := by
    rw [Submodule.coe_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ccRep μ K] with x hx
    rw [hx]
  rw [h1, h2, h3]
  exact integral_norm_mconv_le μ (ccRep_continuous μ F) (ccRep_hasCompactSupport μ F)
    (ccRep_continuous μ K) (ccRep_hasCompactSupport μ K)

/-- Convolution as a continuous bilinear map on the `C_c` subspace. -/
def ccMulCLM : ccSubmodule μ →L[ℂ] ccSubmodule μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (ccMul μ) (fun F F' K => ccMul_add_left μ F F' K)
      (fun c F K => ccMul_smul_left μ c F K) (fun F K K' => ccMul_add_right μ F K K')
      (fun c F K => ccMul_smul_right μ c F K))
    1 (fun F K => by rw [one_mul]; exact norm_ccMul_le μ F K)

theorem ccMulCLM_apply (F K : ccSubmodule μ) : ccMulCLM μ F K = ccMul μ F K := rfl

theorem norm_ccMulCLM_le : ‖ccMulCLM μ‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end CcMul

/-! ### The multiplication on all of `L¹` by double density extension -/

section MulCLM

/-- First extension: `C_c` convolution, extended to an `L¹` first argument. -/
private def mulCLMAux : Lp ℂ 1 μ →L[ℂ] ccSubmodule μ →L[ℂ] Lp ℂ 1 μ :=
  (ccMulCLM μ).extend (ccSubmodule μ).subtypeL

/-- **Convolution as a continuous bilinear multiplication on `L¹(G)`**, obtained from
`C_c × C_c` convolution by extending twice along the dense inclusion of the `C_c`
subspace. -/
def mulCLM : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  ((mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL).flip

/-- On the `C_c` subspace, `mulCLM` is `ccMul`. -/
theorem mulCLM_coe_coe (F K : ccSubmodule μ) :
    mulCLM μ (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ) = ccMul μ F K :=
  calc mulCLM μ (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ)
      = (mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL
          ((ccSubmodule μ).subtypeL K) (F : Lp ℂ 1 μ) := rfl
    _ = (mulCLMAux μ).flip K (F : Lp ℂ 1 μ) :=
        DFunLike.congr_fun (((mulCLMAux μ).flip).extend_eq (denseRange_ccSubtypeL μ)
          (isUniformInducing_ccSubtypeL μ) K) (F : Lp ℂ 1 μ)
    _ = (ccMulCLM μ).extend (ccSubmodule μ).subtypeL ((ccSubmodule μ).subtypeL F) K := rfl
    _ = ccMulCLM μ F K :=
        DFunLike.congr_fun ((ccMulCLM μ).extend_eq (denseRange_ccSubtypeL μ)
          (isUniformInducing_ccSubtypeL μ) F) K
    _ = ccMul μ F K := rfl

/-- **Agreement of the extended multiplication with pointwise convolution** on continuous
compactly supported functions. -/
theorem mulCLM_toLpCc (f g : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)
      = toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs) := by
  have h := mulCLM_coe_coe μ ⟨toLpCc μ f hfc hfs, toLpCc_mem_ccSubmodule μ f hfc hfs⟩
    ⟨toLpCc μ g hgc hgs, toLpCc_mem_ccSubmodule μ g hgc hgs⟩
  rw [h]
  exact ccMul_eq_toLpCc μ hfc hfs hgc hgs (coeFn_toLpCc μ f hfc hfs) (coeFn_toLpCc μ g hgc hgs)

theorem opNorm_mulCLM_le : ‖mulCLM μ‖ ≤ 1 := by
  have he : ∀ x : ccSubmodule μ, ‖x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖(ccSubmodule μ).subtypeL x‖ := by
    intro x
    rw [NNReal.coe_one, one_mul, Submodule.subtypeL_apply, Submodule.coe_norm]
  have h2 := (ccMulCLM μ).opNorm_extend_le (N := 1) (denseRange_ccSubtypeL μ) he
  have h3 := ((mulCLMAux μ).flip).opNorm_extend_le (N := 1) (denseRange_ccSubtypeL μ) he
  rw [NNReal.coe_one, one_mul] at h2 h3
  calc ‖mulCLM μ‖
      = ‖(mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL‖ :=
        ContinuousLinearMap.opNorm_flip _
    _ ≤ ‖(mulCLMAux μ).flip‖ := h3
    _ = ‖mulCLMAux μ‖ := ContinuousLinearMap.opNorm_flip _
    _ ≤ ‖ccMulCLM μ‖ := h2
    _ ≤ 1 := norm_ccMulCLM_le μ

/-- The `L¹` norm bound `‖F * K‖ ≤ ‖F‖ * ‖K‖`. -/
theorem norm_mulCLM_apply_le (F K : Lp ℂ 1 μ) : ‖mulCLM μ F K‖ ≤ ‖F‖ * ‖K‖ := by
  refine ((mulCLM μ).le_opNorm₂ F K).trans ?_
  calc ‖mulCLM μ‖ * ‖F‖ * ‖K‖
      ≤ 1 * ‖F‖ * ‖K‖ := by
        gcongr
        exact opNorm_mulCLM_le μ
    _ = ‖F‖ * ‖K‖ := by rw [one_mul]

/-- Commutativity, by density from `mconv_comm`. -/
theorem mulCLM_comm (F K : Lp ℂ 1 μ) : mulCLM μ F K = mulCLM μ K F := by
  have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      mulCLM μ F (toLpCc μ g hgc hgs) = mulCLM μ (toLpCc μ g hgc hgs) F := by
    intro g hgc hgs
    refine funext_of_dense μ (fun F => mulCLM μ F (toLpCc μ g hgc hgs))
      (fun F => mulCLM μ (toLpCc μ g hgc hgs) F)
      (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous)
      ((mulCLM μ (toLpCc μ g hgc hgs)).continuous) ?_
    intro f hfc hfs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, mulCLM_toLpCc μ g f hgc hgs hfc hfs]
    exact toLpCc_congr μ _ _ _ _ (mconv_comm μ f g)
  refine funext_of_dense μ (fun K => mulCLM μ F K) (fun K => mulCLM μ K F)
    ((mulCLM μ F).continuous) (((mulCLM μ).flip F).continuous) ?_ K
  intro g hgc hgs
  exact step1 g hgc hgs F

/-- Associativity, by density from `mconv_assoc`. -/
theorem mulCLM_assoc (F K H : Lp ℂ 1 μ) :
    mulCLM μ (mulCLM μ F K) H = mulCLM μ F (mulCLM μ K H) := by
  -- all three continuous compactly supported
  have base : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (w : G → ℂ) (hwc : Continuous w) (hws : HasCompactSupport w),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) (toLpCc μ w hwc hws)
        = mulCLM μ (toLpCc μ f hfc hfs)
            (mulCLM μ (toLpCc μ g hgc hgs) (toLpCc μ w hwc hws)) := by
    intro f hfc hfs g hgc hgs w hwc hws
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, mulCLM_toLpCc μ g w hgc hgs hwc hws,
      mulCLM_toLpCc μ (mconv μ f g) w _ _ hwc hws,
      mulCLM_toLpCc μ f (mconv μ g w) hfc hfs _ _]
    exact toLpCc_congr μ _ _ _ _ (mconv_assoc μ hfc hfs hgc hgs hwc hws)
  -- extend in the last argument
  have stepH : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g) (H : Lp ℂ 1 μ),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) H
        = mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ (toLpCc μ g hgc hgs) H) := by
    intro f hfc hfs g hgc hgs
    refine funext_of_dense μ
      (fun H => mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) H)
      (fun H => mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ (toLpCc μ g hgc hgs) H))
      ((mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs))).continuous)
      ((mulCLM μ (toLpCc μ f hfc hfs)).continuous.comp
        (mulCLM μ (toLpCc μ g hgc hgs)).continuous) ?_
    intro w hwc hws
    exact base f hfc hfs g hgc hgs w hwc hws
  -- extend in the middle argument
  have stepK : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (K H : Lp ℂ 1 μ),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) K) H
        = mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ K H) := by
    intro f hfc hfs K H
    refine funext_of_dense μ
      (fun K => mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) K) H)
      (fun K => mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ K H))
      ((((mulCLM μ).flip H).continuous).comp (mulCLM μ (toLpCc μ f hfc hfs)).continuous)
      ((mulCLM μ (toLpCc μ f hfc hfs)).continuous.comp (((mulCLM μ).flip H).continuous)) ?_ K
    intro g hgc hgs
    exact stepH f hfc hfs g hgc hgs H
  -- extend in the first argument
  refine funext_of_dense μ
    (fun F => mulCLM μ (mulCLM μ F K) H) (fun F => mulCLM μ F (mulCLM μ K H))
    ((((mulCLM μ).flip H).continuous).comp (((mulCLM μ).flip K).continuous))
    (((mulCLM μ).flip (mulCLM μ K H)).continuous) ?_ F
  intro f hfc hfs
  exact stepK f hfc hfs K H

end MulCLM

/-! ### The star involution on `L¹` -/

section Star

theorem mstar_congr_ae {f g : G → ℂ} (h : f =ᵐ[μ] g) : mstar f =ᵐ[μ] mstar g := by
  have h2 : (f ∘ fun x : G => x⁻¹) =ᵐ[μ] (g ∘ fun x : G => x⁻¹) :=
    (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h2] with x hx
  simp only [mstar_apply]
  exact congrArg conj hx

/-- The star involution on `L¹`: the class of `mstar` of a representative. -/
def L1star (F : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  ((Lp.memLp F).mstar μ).toLp (mstar ⇑F)

theorem coeFn_L1star (F : Lp ℂ 1 μ) : ⇑(L1star μ F) =ᵐ[μ] mstar ⇑F :=
  MemLp.coeFn_toLp _

theorem L1star_congr {F : Lp ℂ 1 μ} {f : G → ℂ} (h : ⇑F =ᵐ[μ] f) :
    ⇑(L1star μ F) =ᵐ[μ] mstar f :=
  (coeFn_L1star μ F).trans (mstar_congr_ae μ h)

theorem L1star_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    L1star μ (toLpCc μ f hfc hfs) = toLpCc μ (mstar f) hfc.mstar hfs.mstar :=
  Lp.ext ((L1star_congr μ (coeFn_toLpCc μ f hfc hfs)).trans (coeFn_toLpCc μ _ _ _).symm)

theorem L1star_add (F K : Lp ℂ 1 μ) :
    L1star μ (F + K) = L1star μ F + L1star μ K := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_add F K),
    Lp.coeFn_add (L1star μ F) (L1star μ K), coeFn_L1star μ F, coeFn_L1star μ K]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp [mstar_apply, Pi.add_apply]

theorem L1star_sub (F K : Lp ℂ 1 μ) :
    L1star μ (F - K) = L1star μ F - L1star μ K := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_sub F K),
    Lp.coeFn_sub (L1star μ F) (L1star μ K), coeFn_L1star μ F, coeFn_L1star μ K]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]
  simp [mstar_apply, Pi.sub_apply]

theorem L1star_smul (c : ℂ) (F : Lp ℂ 1 μ) :
    L1star μ (c • F) = conj c • L1star μ F := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_smul c F),
    Lp.coeFn_smul (conj c) (L1star μ F), coeFn_L1star μ F] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  simp [mstar_apply, Pi.smul_apply, smul_eq_mul]

theorem L1star_L1star (F : Lp ℂ 1 μ) : L1star μ (L1star μ F) = F := by
  refine Lp.ext ?_
  have h1 : ⇑(L1star μ (L1star μ F)) =ᵐ[μ] mstar (mstar ⇑F) :=
    L1star_congr μ (coeFn_L1star μ F)
  simpa [mstar_mstar] using h1

theorem norm_L1star (F : Lp ℂ 1 μ) : ‖L1star μ F‖ = ‖F‖ := by
  rw [L1star, Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_mstar μ (Lp.aestronglyMeasurable F)

theorem isometry_L1star : Isometry (L1star μ) :=
  Isometry.of_dist_eq fun F K => by
    rw [dist_eq_norm, dist_eq_norm, ← L1star_sub μ F K, norm_L1star μ]

theorem continuous_L1star : Continuous (L1star μ) :=
  (isometry_L1star μ).continuous

/-- The star involution distributes over the extended convolution (the algebra is
commutative, so no order reversal is visible here). -/
theorem L1star_mulCLM (F K : Lp ℂ 1 μ) :
    L1star μ (mulCLM μ F K) = mulCLM μ (L1star μ F) (L1star μ K) := by
  have base : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g),
      L1star μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs))
        = mulCLM μ (L1star μ (toLpCc μ f hfc hfs)) (L1star μ (toLpCc μ g hgc hgs)) := by
    intro f hfc hfs g hgc hgs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, L1star_toLpCc μ (mconv μ f g) _ _,
      L1star_toLpCc μ f hfc hfs, L1star_toLpCc μ g hgc hgs,
      mulCLM_toLpCc μ (mstar f) (mstar g) _ _ _ _]
    exact toLpCc_congr μ _ _ _ _ (mstar_mconv μ f g)
  have stepF : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      L1star μ (mulCLM μ F (toLpCc μ g hgc hgs))
        = mulCLM μ (L1star μ F) (L1star μ (toLpCc μ g hgc hgs)) := by
    intro g hgc hgs
    refine funext_of_dense μ
      (fun F => L1star μ (mulCLM μ F (toLpCc μ g hgc hgs)))
      (fun F => mulCLM μ (L1star μ F) (L1star μ (toLpCc μ g hgc hgs)))
      ((continuous_L1star μ).comp (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous))
      ((((mulCLM μ).flip (L1star μ (toLpCc μ g hgc hgs))).continuous).comp
        (continuous_L1star μ)) ?_
    intro f hfc hfs
    exact base f hfc hfs g hgc hgs
  refine funext_of_dense μ
    (fun K => L1star μ (mulCLM μ F K)) (fun K => mulCLM μ (L1star μ F) (L1star μ K))
    ((continuous_L1star μ).comp ((mulCLM μ F).continuous))
    (((mulCLM μ (L1star μ F)).continuous).comp (continuous_L1star μ)) ?_ K
  intro g hgc hgs
  exact stepF g hgc hgs F

end Star

/-! ### The Banach algebra `L1G` -/

/-- Type synonym for `Lp ℂ 1 μ` carrying the convolution Banach-`*`-algebra structure.
Convert with the identity maps `L1G.ofLp` and `L1G.toLp`. -/
def L1G (μ : Measure G) : Type _ := Lp ℂ 1 μ

namespace L1G

instance : NormedAddCommGroup (L1G μ) :=
  inferInstanceAs (NormedAddCommGroup (Lp ℂ 1 μ))

instance : NormedSpace ℂ (L1G μ) :=
  inferInstanceAs (NormedSpace ℂ (Lp ℂ 1 μ))

instance : CompleteSpace (L1G μ) :=
  inferInstanceAs (CompleteSpace (Lp ℂ 1 μ))

/-- Convert an `Lp` class into `L1G` (the identity map). -/
def ofLp (F : Lp ℂ 1 μ) : L1G μ := F

/-- Convert an `L1G` element into an `Lp` class (the identity map). -/
def toLp (F : L1G μ) : Lp ℂ 1 μ := F

@[simp] theorem toLp_ofLp (F : Lp ℂ 1 μ) : toLp μ (ofLp μ F) = F := rfl
@[simp] theorem ofLp_toLp (F : L1G μ) : ofLp μ (toLp μ F) = F := rfl
@[simp] theorem norm_ofLp (F : Lp ℂ 1 μ) : ‖ofLp μ F‖ = ‖F‖ := rfl
@[simp] theorem norm_toLp (F : L1G μ) : ‖toLp μ F‖ = ‖F‖ := rfl
@[simp] theorem ofLp_add (F K : Lp ℂ 1 μ) : ofLp μ (F + K) = ofLp μ F + ofLp μ K := rfl
@[simp] theorem ofLp_sub (F K : Lp ℂ 1 μ) : ofLp μ (F - K) = ofLp μ F - ofLp μ K := rfl
@[simp] theorem ofLp_smul (c : ℂ) (F : Lp ℂ 1 μ) : ofLp μ (c • F) = c • ofLp μ F := rfl
@[simp] theorem toLp_add (F K : L1G μ) : toLp μ (F + K) = toLp μ F + toLp μ K := rfl
@[simp] theorem toLp_sub (F K : L1G μ) : toLp μ (F - K) = toLp μ F - toLp μ K := rfl
@[simp] theorem toLp_smul (c : ℂ) (F : L1G μ) : toLp μ (c • F) = c • toLp μ F := rfl

/-- The commutative non-unital normed ring structure on `L1G μ`: multiplication is the
density extension `mulCLM` of `C_c` convolution. -/
instance : NonUnitalNormedCommRing (L1G μ) :=
  let base : NormedAddCommGroup (L1G μ) := inferInstanceAs (NormedAddCommGroup (L1G μ))
  { base with
    mul := fun F K => ofLp μ (mulCLM μ (toLp μ F) (toLp μ K))
    left_distrib := fun F K H => by
      show ofLp μ (mulCLM μ (toLp μ F) (toLp μ K + toLp μ H)) = _
      rw [map_add]
      rfl
    right_distrib := fun F K H => by
      show ofLp μ (mulCLM μ (toLp μ F + toLp μ K) (toLp μ H)) = _
      rw [map_add, add_apply]
      rfl
    zero_mul := fun F => by
      show ofLp μ (mulCLM μ 0 (toLp μ F)) = 0
      rw [map_zero, zero_apply]
      rfl
    mul_zero := fun F => by
      show ofLp μ (mulCLM μ (toLp μ F) 0) = 0
      rw [map_zero]
      rfl
    mul_assoc := fun F K H => by
      show ofLp μ (mulCLM μ (mulCLM μ (toLp μ F) (toLp μ K)) (toLp μ H)) = _
      rw [mulCLM_assoc μ]
      rfl
    mul_comm := fun F K => congrArg (ofLp μ) (mulCLM_comm μ (toLp μ F) (toLp μ K))
    norm_mul_le := fun F K => norm_mulCLM_apply_le μ (toLp μ F) (toLp μ K) }

theorem mul_def (F K : L1G μ) : F * K = ofLp μ (mulCLM μ (toLp μ F) (toLp μ K)) := rfl

@[simp] theorem toLp_mul (F K : L1G μ) :
    toLp μ (F * K) = mulCLM μ (toLp μ F) (toLp μ K) := rfl

instance : IsScalarTower ℂ (L1G μ) (L1G μ) where
  smul_assoc c F K := by
    show ofLp μ (mulCLM μ (c • toLp μ F) (toLp μ K))
      = c • ofLp μ (mulCLM μ (toLp μ F) (toLp μ K))
    rw [map_smul, smul_apply]
    rfl

instance : SMulCommClass ℂ (L1G μ) (L1G μ) where
  smul_comm c F K := by
    show c • ofLp μ (mulCLM μ (toLp μ F) (toLp μ K))
      = ofLp μ (mulCLM μ (toLp μ F) (c • toLp μ K))
    rw [(mulCLM μ (toLp μ F)).map_smul]
    rfl

/-- The star ring structure induced by `mstar f x = conj (f x⁻¹)`. -/
instance : StarRing (L1G μ) where
  star F := ofLp μ (L1star μ (toLp μ F))
  star_involutive F := congrArg (ofLp μ) (L1star_L1star μ (toLp μ F))
  star_mul F K := by
    show ofLp μ (L1star μ (mulCLM μ (toLp μ F) (toLp μ K)))
      = ofLp μ (mulCLM μ (L1star μ (toLp μ K)) (L1star μ (toLp μ F)))
    rw [L1star_mulCLM μ, mulCLM_comm μ]
  star_add F K := congrArg (ofLp μ) (L1star_add μ (toLp μ F) (toLp μ K))

theorem star_def (F : L1G μ) : star F = ofLp μ (L1star μ (toLp μ F)) := rfl

instance : StarModule ℂ (L1G μ) where
  star_smul c F := by
    show ofLp μ (L1star μ (c • toLp μ F)) = star c • ofLp μ (L1star μ (toLp μ F))
    rw [L1star_smul μ]
    rfl

/-- The star involution is isometric. -/
theorem norm_star (F : L1G μ) : ‖star F‖ = ‖F‖ :=
  norm_L1star μ (toLp μ F)

instance : NormedStarGroup (L1G μ) :=
  ⟨fun F => le_of_eq (norm_star μ F)⟩

end L1G

/-! ### The approximate identity -/

section ApproximateIdentity

/-- **`C_c`-level approximate identity.** For a continuous compactly supported `v` and
`ε > 0`, there is a neighborhood `U` of `1` such that for every nonnegative continuous
compactly supported `h` supported in `U` with `∫ h ∂μ = 1`, the convolution `h ⋆ v` is
within `ε` of `v` in the `L¹` seminorm. -/
theorem exists_bump_mconv_close (v : G → ℂ) (hv : Continuous v)
    (hv' : HasCompactSupport v) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ h : G → ℝ, Continuous h → HasCompactSupport h →
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ∫ x, ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖ ∂μ ≤ ε := by
  obtain ⟨C, hCcomp, hCmem⟩ := exists_compact_mem_nhds (1 : G)
  set V : Lp ℂ 1 μ := toLpCc μ v hv hv' with hVdef
  set φ : G → ℝ := fun y => ‖translateLp μ 1 y V - V‖ with hφdef
  have hφcont : Continuous φ :=
    ((continuous_translateLp μ 1 ENNReal.one_ne_top V).sub continuous_const).norm
  have hφ1 : φ 1 = 0 := by
    simp only [hφdef, translateLp_one, sub_self, norm_zero]
  -- The translation defect in `L¹`, computed as an integral.
  have hφeq : ∀ y : G, ∫ x, ‖v (y⁻¹ * x) - v x‖ ∂μ = φ y := by
    intro y
    have h2 : ⇑(translateLp μ 1 y V) =ᵐ[μ] mtranslate y v :=
      (coeFn_translateLp μ 1 y V).trans
        ((measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp
          (coeFn_toLpCc μ v hv hv'))
    simp only [hφdef]
    rw [L1.norm_eq_integral_norm]
    refine (integral_congr_ae ?_).symm
    filter_upwards [Lp.coeFn_sub (translateLp μ 1 y V) V, h2, coeFn_toLpCc μ v hv hv']
      with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
    rfl
  refine ⟨interior C ∩ {y | φ y < ε},
    inter_mem (interior_mem_nhds.mpr hCmem)
      ((isOpen_lt hφcont continuous_const).mem_nhds (by simp [hφ1, hε])), ?_⟩
  intro h hc hs h0 hsupp hint
  have hsuppC : tsupport h ⊆ C :=
    hsupp.trans (inter_subset_left.trans interior_subset)
  have hsuppφ : ∀ y ∈ tsupport h, φ y < ε := fun y hy => (hsupp hy).2
  have hcℂ : Continuous fun y => ((h y : ℝ) : ℂ) := Complex.continuous_ofReal.comp hc
  have hsℂ : HasCompactSupport fun y => ((h y : ℝ) : ℂ) :=
    hs.comp_left Complex.ofReal_zero
  have hintℂ : ∫ y, ((h y : ℝ) : ℂ) ∂μ = 1 := by
    have h1 : ∫ y, ((h y : ℝ) : ℂ) ∂μ = ((∫ y, h y ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [h1, hint, Complex.ofReal_one]
  -- integrability of the difference
  have hdiff_int : Integrable (fun x => ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖) μ :=
    (((hcℂ.mconv μ hsℂ hv hv').sub hv).integrable_of_hasCompactSupport
      ((hsℂ.mconv μ hv').sub hv')).norm
  -- the kernel `W x y = h y * ‖v (y⁻¹ x) - v x‖`
  have hWc : Continuous (uncurry fun x y : G => h y * ‖v (y⁻¹ * x) - v x‖) :=
    (hc.comp continuous_snd).mul
      ((hv.comp (continuous_snd.inv.mul continuous_fst)).sub (hv.comp continuous_fst)).norm
  have hWsupp : HasCompactSupport (uncurry fun x y : G => h y * ‖v (y⁻¹ * x) - v x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((hCcomp.mul hv'.isCompact).union hv'.isCompact).prod hs.isCompact) ?_
    rintro ⟨x, y⟩ hp
    have hp' : h y * ‖v (y⁻¹ * x) - v x‖ ≠ 0 := hp
    have hy : y ∈ tsupport h :=
      subset_tsupport h (mem_support.mpr (left_ne_zero_of_mul hp'))
    have hvxne : v (y⁻¹ * x) - v x ≠ 0 := fun h0 =>
      right_ne_zero_of_mul hp' (by rw [h0, norm_zero])
    refine Set.mem_prod.mpr ⟨?_, hy⟩
    by_cases hx : v x = 0
    · left
      have hne : v (y⁻¹ * x) ≠ 0 := fun h0 => hvxne (by rw [h0, hx, sub_zero])
      have hmem : y⁻¹ * x ∈ tsupport v := subset_tsupport v (mem_support.mpr hne)
      have hprod := Set.mul_mem_mul (hsuppC hy) hmem
      rwa [mul_inv_cancel_left] at hprod
    · right
      exact subset_tsupport v (mem_support.mpr hx)
  -- pointwise bound by the partial integral of the kernel
  have hpt : ∀ x, ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖
      ≤ ∫ y, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ := by
    intro x
    have hint1 : Integrable (fun y => ((h y : ℝ) : ℂ) * v (y⁻¹ * x)) μ :=
      integrable_mconv_integrand μ hcℂ hsℂ hv x
    have hint2 : Integrable (fun y => ((h y : ℝ) : ℂ) * v x) μ :=
      (hcℂ.integrable_of_hasCompactSupport hsℂ).mul_const (v x)
    have hvx : v x = ∫ y, ((h y : ℝ) : ℂ) * v x ∂μ := by
      rw [integral_mul_const, hintℂ, one_mul]
    have hdiff : mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x
        = ∫ y, ((h y : ℝ) : ℂ) * (v (y⁻¹ * x) - v x) ∂μ := by
      rw [mconv_apply]
      conv_lhs => rw [hvx]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      ring
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    show ‖((h y : ℝ) : ℂ) * (v (y⁻¹ * x) - v x)‖ = h y * ‖v (y⁻¹ * x) - v x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 y)]
  -- integrate, swap, and estimate
  have hinner : ∀ y, ∫ x, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ = h y * φ y := by
    intro y
    rw [integral_const_mul, hφeq y]
  have hle : ∀ y, h y * φ y ≤ h y * ε := by
    intro y
    rcases eq_or_ne (h y) 0 with hy | hy
    · simp [hy]
    · have hymem : y ∈ tsupport h := subset_tsupport h (mem_support.mpr hy)
      exact mul_le_mul_of_nonneg_left (hsuppφ y hymem).le (h0 y)
  have hint_left : Integrable (fun y => h y * φ y) μ :=
    (integrable_integral_left hWc hWsupp).congr (Eventually.of_forall hinner)
  have hint_right : Integrable (fun y => h y * ε) μ :=
    (hc.integrable_of_hasCompactSupport hs).mul_const ε
  calc ∫ x, ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖ ∂μ
      ≤ ∫ x, ∫ y, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ ∂μ :=
        integral_mono hdiff_int (integrable_integral_right hWc hWsupp) hpt
    _ = ∫ y, ∫ x, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hWc hWsupp
    _ = ∫ y, h y * φ y ∂μ := integral_congr_ae (Eventually.of_forall hinner)
    _ ≤ ∫ y, h y * ε ∂μ := integral_mono hint_left hint_right hle
    _ = ε := by rw [integral_mul_const, hint, one_mul]

namespace L1G

/-- A continuous compactly supported real bump as an element of `L1G μ`. -/
def bump (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h) : L1G μ :=
  ofLp μ (toLpCc μ (fun y => ((h y : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hc)
    (hs.comp_left Complex.ofReal_zero))

/-- A normalized nonnegative bump has `L¹` norm `1`. -/
theorem norm_bump (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∫ x, h x ∂μ = 1) : ‖bump μ h hc hs‖ = 1 := by
  show ‖toLpCc μ (fun y => ((h y : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hc)
    (hs.comp_left Complex.ofReal_zero)‖ = 1
  rw [norm_toLpCc]
  calc ∫ x, ‖((h x : ℝ) : ℂ)‖ ∂μ
      = ∫ x, h x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ‖((h x : ℝ) : ℂ)‖ = h x
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    _ = 1 := h1

/-- **`L¹`-level approximate identity.** For every `F ∈ L¹(G)` and `ε > 0` there is a
neighborhood `U` of `1` such that `‖h * F - F‖ ≤ ε` for every normalized nonnegative bump
`h` supported in `U`. -/
theorem exists_bump_mul_close (F : L1G μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h),
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ‖bump μ h hc hs * F - F‖ ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨v, hvc, hvs, -, hv⟩ := exists_hasCompactSupport_integral_norm_sub_le
    (memLp_one_iff_integrable.mp (Lp.memLp (toLp μ F))) hε3
  obtain ⟨U, hU, hUprop⟩ := exists_bump_mconv_close μ v hvc hvs hε3
  refine ⟨U, hU, ?_⟩
  intro h hc hs h0 hsupp hint
  -- work at the `Lp` level throughout
  set Bp : Lp ℂ 1 μ := toLpCc μ (fun y => ((h y : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hc) (hs.comp_left Complex.ofReal_zero) with hBpdef
  set Fp : Lp ℂ 1 μ := toLp μ F with hFpdef
  set Vp : Lp ℂ 1 μ := toLpCc μ v hvc hvs with hVpdef
  have hBnorm : ‖Bp‖ = 1 := norm_bump μ h hc hs h0 hint
  have hFV : ‖Fp - Vp‖ ≤ ε / 3 := by
    rw [norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
    filter_upwards [coeFn_toLpCc μ v hvc hvs] with x hx
    rw [hVpdef, hx]
  have hBV : ‖mulCLM μ Bp Vp - Vp‖ ≤ ε / 3 := by
    rw [hBpdef, hVpdef,
      mulCLM_toLpCc μ (fun y => ((h y : ℝ) : ℂ)) v _ _ hvc hvs, norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hUprop h hc hs h0 hsupp hint)
    filter_upwards [coeFn_toLpCc μ (mconv μ (fun y => ((h y : ℝ) : ℂ)) v) _ _,
      coeFn_toLpCc μ v hvc hvs] with x h1 h2
    rw [h1, h2]
  show ‖mulCLM μ Bp Fp - Fp‖ ≤ ε
  have hdecomp : mulCLM μ Bp Fp - Fp
      = mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp) + (Vp - Fp) := by
    rw [map_sub]
    abel
  calc ‖mulCLM μ Bp Fp - Fp‖
      = ‖mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp) + (Vp - Fp)‖ := by rw [hdecomp]
    _ ≤ ‖mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp)‖ + ‖Vp - Fp‖ := norm_add_le _ _
    _ ≤ ‖mulCLM μ Bp (Fp - Vp)‖ + ‖mulCLM μ Bp Vp - Vp‖ + ‖Vp - Fp‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖Bp‖ * ‖Fp - Vp‖ + (ε / 3) + (ε / 3) :=
        add_le_add (add_le_add (norm_mulCLM_apply_le μ Bp (Fp - Vp)) hBV)
          (by rw [norm_sub_rev]; exact hFV)
    _ ≤ 1 * (ε / 3) + (ε / 3) + (ε / 3) := by
        rw [hBnorm, one_mul, one_mul]
        exact add_le_add (add_le_add hFV le_rfl) le_rfl
    _ = ε := by ring

end L1G

end ApproximateIdentity

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Polars in the Pontryagin dual, and the topology of the dual group

This file studies the compact-open topology of `PontryaginDual G` (`= G →ₜ* Circle`) for a
topological abelian group `G`.

## Main definitions and results

* `Circle.closure_centeredArc`: for `0 < r ≤ π`, the closure of the open arc
  `Circle.centeredArc r` is the closed arc `{z | |Complex.arg z| ≤ r}`.
* `Circle.abs_arg_le_div_of_pow_mem_centeredArc`: quantitative power control on the circle:
  if `z, z ^ 2, …, z ^ m` all lie in the closed quarter arc, then `|Complex.arg z| ≤ π / (4 * m)`.
* `Circle.norm_coe_sub_one_le_abs_arg`: the chord is shorter than the arc:
  `‖(z : ℂ) - 1‖ ≤ |Complex.arg z|`.
* `PontryaginDual.polar S`: the set of characters mapping `S` into the closed quarter arc
  `closure (Circle.centeredArc (π / 4))`.
* `PontryaginDual.isCompact_polar`: the polar of a neighborhood of `1` in `G` is compact
  (equicontinuity + Arzelà–Ascoli).  No local compactness of `G` is needed.
* `PontryaginDual.hasBasis_nhds_one`: the sets `{χ | ∀ x ∈ K, χ x ∈ Circle.centeredArc r}`,
  for `K ⊆ G` compact and `0 < r ≤ π`, form a neighborhood basis of `1` in `PontryaginDual G`;
  `PontryaginDual.hasBasis_nhds` is the version translated to an arbitrary character.
* `PontryaginDual.eventually_uniform_arc`: characters near `1` are uniformly close to `1` on
  compact sets, in the norm of `ℂ`.
-/


open Filter Function Real Set Topology

namespace Circle

/-- For `0 < r ≤ π`, the closure of the open centered arc of half-length `r` is the
corresponding closed arc `{z | |Complex.arg z| ≤ r}`. -/
theorem closure_centeredArc {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    closure (centeredArc r) = {z : Circle | |Complex.arg z| ≤ r} := by
  have himg : Circle.exp '' Icc (-r) r = {z : Circle | |Complex.arg z| ≤ r} := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rcases eq_or_lt_of_le ((neg_le_neg hrπ).trans ht1) with heq | hlt
      · have hrpi : π ≤ r := by rw [← heq] at ht1; linarith
        have hexp : Circle.exp t = Circle.exp π := by
          rw [← heq, show -π = π - 2 * π by ring, Circle.exp_sub_two_pi]
        simp only [Set.mem_setOf_eq, hexp,
          Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
        rw [abs_of_nonneg Real.pi_nonneg]
        linarith
      · simp only [Set.mem_setOf_eq, Circle.arg_exp hlt (ht2.trans hrπ)]
        exact abs_le.mpr ⟨ht1, ht2⟩
    · intro hz
      exact ⟨Complex.arg z, abs_le.mp hz, Circle.exp_arg z⟩
  rw [← himg]
  refine Set.Subset.antisymm
    (closure_minimal (Set.image_mono fun t ht ↦ ?_)
      ((isCompact_Icc.image Circle.exp.continuous).isClosed)) ?_
  · exact abs_le.mp ht.le
  · rw [show Icc (-r) r = closure (Ioo (-r) r) from (closure_Ioo (by linarith)).symm]
    refine (image_closure_subset_closure_image Circle.exp.continuous).trans (closure_mono ?_)
    exact Set.image_mono fun t ht ↦ abs_lt.mpr ⟨ht.1, ht.2⟩

theorem mem_closure_centeredArc {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) {z : Circle} :
    z ∈ closure (centeredArc r) ↔ |Complex.arg z| ≤ r := by
  rw [closure_centeredArc hr hrπ]
  exact Iff.rfl

/-- Quantitative power control on the circle: if `z, z ^ 2, …, z ^ m` all lie in the closed
quarter arc `closure (centeredArc (π / 4))`, then `|Complex.arg z| ≤ π / (4 * m)`. -/
theorem abs_arg_le_div_of_pow_mem_centeredArc {z : Circle} {m : ℕ} (hm : 0 < m)
    (h : ∀ k, 1 ≤ k → k ≤ m → z ^ k ∈ closure (Circle.centeredArc (π / 4))) :
    |Complex.arg z| ≤ π / (4 * m) := by
  have hπ := Real.pi_pos
  have hmem : ∀ k, 1 ≤ k → k ≤ m → |Complex.arg ((z ^ k : Circle) : ℂ)| ≤ π / 4 := fun k h1 h2 ↦
    (mem_closure_centeredArc (by positivity) (by linarith)).mp (h k h1 h2)
  have h1 : |Complex.arg (z : ℂ)| ≤ π / 4 := by simpa using hmem 1 le_rfl hm
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ m → (k : ℝ) * |Complex.arg (z : ℂ)| ≤ π / 4 := by
    intro k
    induction k with
    | zero => exact fun hk ↦ absurd hk (by omega)
    | succ n ih =>
      intro _ hnm
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using h1
      · have hih : (n : ℝ) * |Complex.arg (z : ℂ)| ≤ π / 4 := ih hn (Nat.le_of_succ_le hnm)
        have hcast : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        have habs : |((n : ℝ) + 1) * Complex.arg (z : ℂ)| ≤ π / 2 := by
          rw [abs_mul, abs_of_nonneg hcast, add_mul, one_mul]
          linarith
        obtain ⟨hb1, hb2⟩ := abs_le.mp habs
        have hzpow : (z ^ (n + 1) : Circle)
            = Circle.exp (((n : ℝ) + 1) * Complex.arg (z : ℂ)) := by
          rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ← nsmul_eq_mul,
            Circle.exp_nsmul, Circle.exp_arg]
        have harg : Complex.arg ((z ^ (n + 1) : Circle) : ℂ)
            = ((n : ℝ) + 1) * Complex.arg (z : ℂ) := by
          rw [hzpow]
          exact Circle.arg_exp (by linarith) (by linarith)
        have hle := hmem (n + 1) (by omega) hnm
        rw [harg, abs_mul, abs_of_nonneg hcast] at hle
        calc ((n + 1 : ℕ) : ℝ) * |Complex.arg (z : ℂ)|
            = ((n : ℝ) + 1) * |Complex.arg (z : ℂ)| := by push_cast; ring
          _ ≤ π / 4 := hle
  have hfin := key m hm le_rfl
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (m : ℝ))]
  calc |Complex.arg (z : ℂ)| * (4 * (m : ℝ))
      = 4 * ((m : ℝ) * |Complex.arg (z : ℂ)|) := by ring
    _ ≤ 4 * (π / 4) := by linarith
    _ = π := by ring

/-- The chord is shorter than the arc: `‖(z : ℂ) - 1‖ ≤ |Complex.arg z|`. -/
theorem norm_coe_sub_one_le_abs_arg (z : Circle) :
    ‖(z : ℂ) - 1‖ ≤ |Complex.arg z| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Complex.arg (z : ℂ))
  rwa [mul_comm, ← Circle.coe_exp, Circle.exp_arg, Real.norm_eq_abs] at h

end Circle

namespace PontryaginDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

instance : ContinuousEvalConst (PontryaginDual G) G Circle :=
  inferInstanceAs (ContinuousEvalConst (G →ₜ* Circle) G Circle)

/-- The polar of a set `S ⊆ G`: the set of characters mapping `S` into the closed quarter
arc `closure (Circle.centeredArc (π / 4))`. -/
def polar (S : Set G) : Set (PontryaginDual G) :=
  {χ | ∀ x ∈ S, χ x ∈ closure (Circle.centeredArc (π / 4))}

@[simp]
theorem mem_polar {S : Set G} {χ : PontryaginDual G} :
    χ ∈ polar S ↔ ∀ x ∈ S, χ x ∈ closure (Circle.centeredArc (π / 4)) :=
  Iff.rfl

theorem one_mem_polar (S : Set G) : (1 : PontryaginDual G) ∈ polar S := by
  intro x _
  rw [one_apply]
  refine subset_closure ((Circle.mem_centeredArc (by linarith [Real.pi_pos])).mpr ?_)
  simpa using (by positivity : (0 : ℝ) < π / 4)

theorem polar_anti {S T : Set G} (h : S ⊆ T) : polar T ⊆ polar S :=
  fun _ hχ x hx ↦ hχ x (h hx)

theorem isClosed_polar (S : Set G) : IsClosed (polar S) := by
  have : polar S = ⋂ x ∈ S,
      (fun χ : PontryaginDual G ↦ χ x) ⁻¹' closure (Circle.centeredArc (π / 4)) := by
    ext χ
    simp only [mem_polar, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact isClosed_biInter fun x _ ↦ isClosed_closure.preimage (continuous_eval_const x)

/-- The family of (not necessarily continuous) monoid homomorphisms mapping a neighborhood `U`
of `1` into the closed quarter arc is equicontinuous at `1`. -/
private theorem equicontinuousAt_one_polar [IsTopologicalGroup G] {U : Set G}
    (hU : U ∈ nhds (1 : G)) :
    EquicontinuousAt
      (fun f : {f : G →* Circle | ∀ x ∈ U, f x ∈ closure (Circle.centeredArc (π / 4))} ↦
        (f : G → Circle)) 1 := by
  rw [Circle.hasBasis_centeredArc_div_two_pow.uniformity_of_nhds_one.equicontinuousAt_iff_right]
  refine fun n _ ↦ ?_
  have hV : (⋂ k ∈ Finset.Icc 1 (2 ^ (n + 1)), (· ^ k) ⁻¹' U) ∈ nhds (1 : G) := by
    rw [Filter.biInter_finset_mem]
    exact fun k _ ↦ (continuous_pow k).continuousAt.preimage_mem_nhds (by rwa [one_pow])
  refine Filter.eventually_iff_exists_mem.mpr ⟨_, hV, fun y hy ⟨f, hf⟩ ↦ ?_⟩
  change f y / f 1 ∈ Circle.centeredArc (π / 2 ^ (n + 1))
  rw [_root_.map_one, div_one,
    Circle.mem_centeredArc (div_le_self Real.pi_nonneg (one_le_pow₀ one_le_two))]
  have hpow : ∀ k, 1 ≤ k → k ≤ 2 ^ (n + 1) →
      f y ^ k ∈ closure (Circle.centeredArc (π / 4)) := by
    intro k hk1 hk2
    rw [← map_pow]
    exact hf _ (Set.mem_iInter₂.mp hy k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
  calc |Complex.arg (f y : ℂ)|
      ≤ π / (4 * ((2 ^ (n + 1) : ℕ) : ℝ)) :=
        Circle.abs_arg_le_div_of_pow_mem_centeredArc (by positivity) hpow
    _ < π / 2 ^ (n + 1) := by
        have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
        apply div_lt_div_of_pos_left Real.pi_pos h2
        push_cast
        linarith

/-- The polar of a neighborhood of `1` in `G` is a compact subset of the Pontryagin dual.
(No local compactness of `G` is required.) -/
theorem isCompact_polar [IsTopologicalGroup G] {U : Set G} (hU : U ∈ nhds (1 : G)) :
    IsCompact (polar U) := by
  have h := equicontinuous_of_equicontinuousAt_one _ (equicontinuousAt_one_polar hU)
  let S1 : Set (G →* Circle) :=
    {f | ∀ x ∈ U, f x ∈ closure (Circle.centeredArc (π / 4))}
  replace h : Equicontinuous ((↑) : S1 → G → Circle) := h
  let S2 : Set (PontryaginDual G) := polar U
  let S3 : Set C(G, Circle) := ContinuousMonoidHom.toContinuousMap '' S2
  let S4 : Set (G → Circle) := (↑) '' S3
  have hS4 : S4 = (↑) '' S1 := by
    ext u
    constructor
    · rintro ⟨-, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, h.continuous ⟨f, hf⟩⟩, ⟨⟨f, h.continuous ⟨f, hf⟩⟩, hf, rfl⟩, rfl⟩
  replace h : Equicontinuous ((↑) : S3 → G → Circle) := by
    rw [equicontinuous_iff_range, ← Set.image_eq_range] at h ⊢
    rwa [← hS4] at h
  replace hS4 : S4 = Set.pi U (fun _ ↦ closure (Circle.centeredArc (π / 4))) ∩
      Set.range ((↑) : (G →* Circle) → G → Circle) := by
    simp_rw [hS4, Set.ext_iff, Set.mem_image, S1, Set.mem_setOf_eq]
    exact fun u ↦ ⟨fun ⟨g, hg, hu⟩ ↦ hu ▸ ⟨hg, g, rfl⟩, fun ⟨hg, g, hu⟩ ↦ ⟨g, hu ▸ hg, hu⟩⟩
  replace hS4 : IsClosed S4 :=
    hS4.symm ▸ (isClosed_set_pi fun _ _ ↦ isClosed_closure).inter
      (MonoidHom.isClosed_range_coe G Circle)
  exact (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).isCompact_iff.mpr
    (ArzelaAscoli.isCompact_of_equicontinuous S3 hS4.isCompact h)

/-- The sets `{χ | ∀ x ∈ K, χ x ∈ Circle.centeredArc r}`, for `K ⊆ G` compact and `0 < r ≤ π`,
form a neighborhood basis of `1` in the Pontryagin dual. -/
theorem hasBasis_nhds_one :
    (nhds (1 : PontryaginDual G)).HasBasis
      (fun p : Set G × ℝ ↦ IsCompact p.1 ∧ 0 < p.2 ∧ p.2 ≤ π)
      (fun p ↦ {χ | ∀ x ∈ p.1, χ x ∈ Circle.centeredArc p.2}) := by
  rw [Filter.hasBasis_iff]
  intro t
  constructor
  · intro ht
    have hcomap := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).basis_nhds
      (x := (1 : PontryaginDual G))
      (nhds_basis_uniformity' ContinuousMap.hasBasis_compactConvergenceUniformity)
    obtain ⟨⟨K, V⟩, ⟨hK, hV⟩, hsub⟩ := hcomap.mem_iff.mp ht
    obtain ⟨n, -, hn⟩ := Circle.hasBasis_centeredArc_div_two_pow.mem_iff.mp
      (UniformSpace.ball_mem_nhds (1 : Circle) hV)
    exact ⟨(K, π / 2 ^ (n + 1)),
      ⟨hK, by positivity, div_le_self Real.pi_nonneg (one_le_pow₀ one_le_two)⟩,
      fun χ hχ ↦ hsub fun x hx ↦ hn (hχ x hx)⟩
  · rintro ⟨⟨K, r⟩, ⟨hK, hr, hrπ⟩, hsub⟩
    refine Filter.mem_of_superset ?_ hsub
    have hopen : IsOpen {χ : PontryaginDual G | ∀ x ∈ K, χ x ∈ Circle.centeredArc r} :=
      isOpen_induced (ContinuousMap.isOpen_setOf_mapsTo hK (Circle.isOpen_centeredArc r))
    refine hopen.mem_nhds fun x hx ↦ ?_
    rw [Circle.mem_centeredArc hrπ]
    simpa using hr

/-- Translation of `PontryaginDual.hasBasis_nhds_one` to the neighborhood filter of an
arbitrary character `χ₀`. -/
theorem hasBasis_nhds [IsTopologicalGroup G] (χ₀ : PontryaginDual G) :
    (nhds χ₀).HasBasis
      (fun p : Set G × ℝ ↦ IsCompact p.1 ∧ 0 < p.2 ∧ p.2 ≤ π)
      (fun p ↦ {χ | ∀ x ∈ p.1, χ x / χ₀ x ∈ Circle.centeredArc p.2}) := by
  have h := (hasBasis_nhds_one (G := G)).comap (· * χ₀⁻¹)
  rw [nhds_translation_mul_inv] at h
  refine h.to_hasBasis (fun p hp ↦ ⟨p, hp, fun χ hχ x hx ↦ ?_⟩)
    (fun p hp ↦ ⟨p, hp, fun χ hχ x hx ↦ ?_⟩)
  · have h' := hχ x hx
    rwa [div_eq_mul_inv] at h'
  · rw [div_eq_mul_inv]
    exact hχ x hx

/-- Characters near `1` in the Pontryagin dual map a fixed compact set into a fixed small
arc around `1`. -/
theorem eventually_mem_centeredArc {K : Set G} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) (hrπ : r ≤ π) :
    ∀ᶠ χ in nhds (1 : PontryaginDual G), ∀ x ∈ K, χ x ∈ Circle.centeredArc r :=
  hasBasis_nhds_one.mem_of_mem (i := (K, r)) ⟨hK, hr, hrπ⟩

/-- Characters near `1` in the Pontryagin dual are uniformly close to `1` on compact sets,
in the norm of `ℂ`. -/
theorem eventually_uniform_arc {K : Set G} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) (hrπ : r ≤ π) :
    ∀ᶠ χ in nhds (1 : PontryaginDual G), ∀ x ∈ K, ‖(χ x : ℂ) - 1‖ < r := by
  filter_upwards [eventually_mem_centeredArc hK hr hrπ] with χ hχ x hx
  exact (Circle.norm_coe_sub_one_le_abs_arg (χ x)).trans_lt
    ((Circle.mem_centeredArc hrπ).mp (hχ x hx))

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# The Fourier transform on a locally compact abelian group

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
defines the Fourier transform of `f : G → ℂ` as the function on the Pontryagin dual

`fourierTransform μ f χ = ∫ x, f x * conj (χ x : ℂ) ∂μ`

and develops its basic theory for integrable `f`.

## Main definitions

* `fourierTransform μ f`: the Fourier transform of `f`, a function `PontryaginDual G → ℂ`.

## Main results

* Linearity and the `L¹` bound: `fourierTransform_add`, `fourierTransform_sub`,
  `fourierTransform_smul`, `norm_fourierTransform_le`, `norm_fourierTransform_sub_le`,
  together with `MeasureTheory.Integrable.mul_conj_char` (integrability of the integrand)
  and `fourierTransform_congr_ae`.
* Symmetries: `fourierTransform_mstar` (the transform intertwines the star involution with
  complex conjugation), `fourierTransform_mtranslate` (translation becomes modulation) and
  `fourierTransform_mul_char` (modulation becomes translation in the dual).
* `fourierTransform_mconv`: the transform of a convolution of two continuous compactly
  supported functions is the product of the transforms.
* `continuous_fourierTransform`: the Fourier transform of an integrable function is
  continuous on the dual group.
* `tendsto_fourierTransform_cocompact` (**Riemann–Lebesgue lemma**): the Fourier transform
  of an integrable function vanishes at infinity on the dual group.  The proof combines the
  translation identity with compactness of polars of neighborhoods of `1`
  (`PontryaginDual.isCompact_polar`) and continuity of translation on `L¹`.
* `exists_nhds_forall_bump_fourierTransform_close`: Fourier transforms of normalized bumps
  supported near `1` are uniformly close to `1` on compact subsets of the dual group.
-/


open Filter Function MeasureTheory Real Set Topology
open scoped ComplexConjugate ENNReal

-- The main section below deliberately uses one coarse hypothesis block (locally compact
-- Hausdorff abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

/-! ### A chord bound on the circle -/

namespace Circle

/-- Points of the circle whose argument stays away from `0` are quantitatively far from `1`:
if `π / 4 ≤ |arg z|` then `√2 / 2 ≤ ‖(z : ℂ) - 1‖`. -/
theorem sqrt_two_div_two_le_norm_coe_sub_one {z : Circle}
    (hz : π / 4 ≤ |Complex.arg (z : ℂ)|) :
    Real.sqrt 2 / 2 ≤ ‖(z : ℂ) - 1‖ := by
  obtain ⟨t, ht1, ht2, rfl⟩ : ∃ t : ℝ, -π < t ∧ t ≤ π ∧ Circle.exp t = z :=
    ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, Circle.exp_arg z⟩
  rw [Circle.arg_exp ht1 ht2] at hz
  rw [Circle.coe_exp]
  have hcos : Real.cos t ≤ Real.sqrt 2 / 2 := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (abs_le.mpr ⟨ht1.le, ht2⟩) hz
  have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq t, Real.sqrt_nonneg 2,
      sq_nonneg (Real.sqrt 2 - 3 / 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

end Circle

namespace PontryaginDual

/-! ### Comparing two characters through their quotient -/

section DualHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The pointwise distance of two characters is the pointwise distance of their quotient
from `1`. -/
theorem norm_coe_sub_coe (χ χ₀ : PontryaginDual G) (x : G) :
    ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ = ‖((χ / χ₀) x : ℂ) - 1‖ := by
  have hsplit : (χ x : ℂ) - (χ₀ x : ℂ) = (((χ / χ₀) x : ℂ) - 1) * (χ₀ x : ℂ) := by
    have hdiv : (χ / χ₀) x = χ x / χ₀ x := rfl
    rw [hdiv, Circle.coe_div, sub_mul, one_mul,
      div_mul_cancel₀ _ (Circle.coe_ne_zero (χ₀ x))]
  rw [hsplit, norm_mul, Circle.norm_coe, mul_one]

end DualHelpers

/-! ### Definition and measure-independent lemmas -/

section Def

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The Fourier transform of `f : G → ℂ` with respect to the measure `μ`, as a function on
the Pontryagin dual: `fourierTransform μ f χ = ∫ x, f x * conj (χ x) ∂μ`. -/
def fourierTransform (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ x, f x * conj (χ x : ℂ) ∂μ

theorem fourierTransform_apply (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ f χ = ∫ x, f x * conj (χ x : ℂ) ∂μ := rfl

/-- The Fourier transform only depends on the almost-everywhere class. -/
theorem fourierTransform_congr_ae {μ : Measure G} {f g : G → ℂ} (h : f =ᵐ[μ] g) :
    fourierTransform μ f = fourierTransform μ g := by
  funext χ
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The Fourier transform is homogeneous. -/
theorem fourierTransform_smul (μ : Measure G) (c : ℂ) (f : G → ℂ) :
    fourierTransform μ (c • f) = c • fourierTransform μ f := by
  funext χ
  calc fourierTransform μ (c • f) χ
      = ∫ x, c * (f x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [mul_assoc]
    _ = c * fourierTransform μ f χ := integral_const_mul _ _
    _ = (c • fourierTransform μ f) χ := rfl

/-- The trivial `L¹` bound for the Fourier transform. -/
theorem norm_fourierTransform_le (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    ‖fourierTransform μ f χ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  rw [fourierTransform_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]

end Def

/-! ### The Fourier transform over a Haar measure -/

section Haar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

variable {f g : G → ℂ}

/-- The integrand of the Fourier transform of an integrable function is integrable. -/
theorem _root_.MeasureTheory.Integrable.mul_conj_char (hf : Integrable f μ)
    (χ : PontryaginDual G) : Integrable (fun x => f x * conj (χ x : ℂ)) μ :=
  hf.mul_bdd (c := 1)
    ((Complex.continuous_conj.comp
      (continuous_induced_dom.comp (map_continuous χ))).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [RCLike.norm_conj, Circle.norm_coe])

/-- The Fourier transform is additive on integrable functions. -/
theorem fourierTransform_add (hf : Integrable f μ) (hg : Integrable g μ) :
    fourierTransform μ (f + g) = fourierTransform μ f + fourierTransform μ g := by
  funext χ
  calc fourierTransform μ (f + g) χ
      = ∫ x, (f x * conj (χ x : ℂ) + g x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply, add_mul]
    _ = fourierTransform μ f χ + fourierTransform μ g χ :=
        integral_add (hf.mul_conj_char μ χ) (hg.mul_conj_char μ χ)
    _ = (fourierTransform μ f + fourierTransform μ g) χ := rfl

/-- The Fourier transform is subtractive on integrable functions. -/
theorem fourierTransform_sub (hf : Integrable f μ) (hg : Integrable g μ) :
    fourierTransform μ (f - g) = fourierTransform μ f - fourierTransform μ g := by
  funext χ
  calc fourierTransform μ (f - g) χ
      = ∫ x, (f x * conj (χ x : ℂ) - g x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.sub_apply, sub_mul]
    _ = fourierTransform μ f χ - fourierTransform μ g χ :=
        integral_sub (hf.mul_conj_char μ χ) (hg.mul_conj_char μ χ)
    _ = (fourierTransform μ f - fourierTransform μ g) χ := rfl

/-- `L¹` bound for the difference of two Fourier transforms. -/
theorem norm_fourierTransform_sub_le (hf : Integrable f μ) (hg : Integrable g μ)
    (χ : PontryaginDual G) :
    ‖fourierTransform μ f χ - fourierTransform μ g χ‖ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  have hsub : ∫ x, (f x - g x) * conj (χ x : ℂ) ∂μ
      = fourierTransform μ f χ - fourierTransform μ g χ :=
    calc ∫ x, (f x - g x) * conj (χ x : ℂ) ∂μ
        = ∫ x, (f x * conj (χ x : ℂ) - g x * conj (χ x : ℂ)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          ring
      _ = fourierTransform μ f χ - fourierTransform μ g χ :=
          integral_sub (hf.mul_conj_char μ χ) (hg.mul_conj_char μ χ)
  rw [← hsub]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]

/-- The Fourier transform intertwines the star involution `mstar` with complex
conjugation. -/
theorem fourierTransform_mstar (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ (mstar f) χ = conj (fourierTransform μ f χ) := by
  calc fourierTransform μ (mstar f) χ
      = ∫ x, conj (f x⁻¹ * conj (χ x⁻¹ : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [mstar_apply, _root_.map_mul, map_inv, Circle.coe_inv_eq_conj, RCLike.conj_conj]
    _ = ∫ x, conj (f x * conj (χ x : ℂ)) ∂μ :=
        integral_inv_eq_self (fun x => conj (f x * conj (χ x : ℂ))) μ
    _ = conj (fourierTransform μ f χ) := integral_conj

/-- Translation becomes modulation under the Fourier transform:
`𝓕 (mtranslate a f) χ = conj (χ a) * 𝓕 f χ`. -/
theorem fourierTransform_mtranslate (f : G → ℂ) (a : G) (χ : PontryaginDual G) :
    fourierTransform μ (mtranslate a f) χ = conj (χ a : ℂ) * fourierTransform μ f χ := by
  calc fourierTransform μ (mtranslate a f) χ
      = ∫ x, f (a⁻¹ * (a * x)) * conj (χ (a * x) : ℂ) ∂μ :=
        (integral_mul_left_eq_self (fun x => f (a⁻¹ * x) * conj (χ x : ℂ)) a).symm
    _ = ∫ x, conj (χ a : ℂ) * (f x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [inv_mul_cancel_left, _root_.map_mul, Circle.coe_mul]
        ring
    _ = conj (χ a : ℂ) * fourierTransform μ f χ := integral_const_mul _ _

/-- Modulation becomes translation in the dual group under the Fourier transform:
`𝓕 (f · η) χ = 𝓕 f (χ / η)`. -/
theorem fourierTransform_mul_char (f : G → ℂ) (η χ : PontryaginDual G) :
    fourierTransform μ (fun x => f x * (η x : ℂ)) χ = fourierTransform μ f (χ / η) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f x * (η x : ℂ) * conj (χ x : ℂ) = f x * conj ((χ / η) x : ℂ)
  have hkey : conj (((χ / η) x : Circle) : ℂ) = conj (χ x : ℂ) * (η x : ℂ) := by
    have hdiv : (χ / η) x = χ x / η x := rfl
    rw [hdiv, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
    congr 1
    rw [inv_div, div_eq_mul_inv, mul_comm]
  rw [hkey]
  ring

/-- The Fourier transform maps convolution of continuous compactly supported functions to
pointwise multiplication. -/
theorem fourierTransform_mconv (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) (χ : PontryaginDual G) :
    fourierTransform μ (mconv μ f g) χ = fourierTransform μ f χ * fourierTransform μ g χ := by
  have hχcont : Continuous fun x : G => conj (χ x : ℂ) :=
    Complex.continuous_conj.comp (continuous_induced_dom.comp (map_continuous χ))
  have hkc : Continuous (uncurry fun x y : G => f y * g (y⁻¹ * x) * conj (χ x : ℂ)) :=
    (mconv_kernel_continuous hf hg).mul (hχcont.comp continuous_fst)
  have hks : HasCompactSupport (uncurry fun x y : G => f y * g (y⁻¹ * x) * conj (χ x : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) fun p hp => ?_
    have hp' : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
    exact mconv_kernel_support_subset hp'
  calc fourierTransform μ (mconv μ f g) χ
      = ∫ x, ∫ y, f y * g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ x, f y * g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hkc hks
    _ = ∫ y, f y * conj (χ y : ℂ) * fourierTransform μ g χ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        calc ∫ x, f y * g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ
            = ∫ x, f y * (g (y⁻¹ * x) * conj (χ x : ℂ)) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              ring
          _ = f y * ∫ x, g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ := integral_const_mul _ _
          _ = f y * fourierTransform μ (mtranslate y g) χ := rfl
          _ = f y * (conj (χ y : ℂ) * fourierTransform μ g χ) := by
              rw [fourierTransform_mtranslate μ g y χ]
          _ = f y * conj (χ y : ℂ) * fourierTransform μ g χ := by ring
    _ = (∫ y, f y * conj (χ y : ℂ) ∂μ) * fourierTransform μ g χ := integral_mul_const _ _
    _ = fourierTransform μ f χ * fourierTransform μ g χ := rfl

/-! ### Continuity of the Fourier transform -/

/-- The Fourier transform of an integrable function is a continuous function on the
Pontryagin dual. -/
theorem continuous_fourierTransform (hf : Integrable f μ) :
    Continuous (fourierTransform μ f) := by
  rw [continuous_iff_continuousAt]
  intro χ₀
  have key : Tendsto (fourierTransform μ f) (nhds χ₀)
      (nhds (fourierTransform μ f χ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨v, hvc, hvs, hvi, hvclose⟩ :=
      exists_hasCompactSupport_integral_norm_sub_le hf
        (show (0 : ℝ) < ε / 4 by linarith)
    set I : ℝ := ∫ x, ‖v x‖ ∂μ with hIdef
    have hI0 : (0 : ℝ) ≤ I := integral_nonneg fun x => norm_nonneg _
    have hden : (0 : ℝ) < 4 * (I + 1) := by linarith
    set r : ℝ := min π (ε / (4 * (I + 1))) with hrdef
    have hrpos : 0 < r := lt_min Real.pi_pos (div_pos hε hden)
    have hrπ : r ≤ π := min_le_left _ _
    have hdiv : Tendsto (fun χ : PontryaginDual G => χ / χ₀) (nhds χ₀) (nhds 1) := by
      have hc : Continuous fun χ : PontryaginDual G => χ / χ₀ :=
        continuous_id.div' continuous_const
      have h2 := hc.tendsto χ₀
      rwa [div_self'] at h2
    filter_upwards [hdiv.eventually
      (PontryaginDual.eventually_uniform_arc hvs.isCompact hrpos hrπ)] with χ hχ
    rw [dist_eq_norm]
    have h1 : ‖fourierTransform μ f χ - fourierTransform μ v χ‖ ≤ ε / 4 :=
      (norm_fourierTransform_sub_le μ hf hvi χ).trans hvclose
    have hvclose' : ∫ x, ‖v x - f x‖ ∂μ ≤ ε / 4 := by
      have heq : ∫ x, ‖v x - f x‖ ∂μ = ∫ x, ‖f x - v x‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => norm_sub_rev _ _)
      rw [heq]
      exact hvclose
    have h3 : ‖fourierTransform μ v χ₀ - fourierTransform μ f χ₀‖ ≤ ε / 4 :=
      (norm_fourierTransform_sub_le μ hvi hf χ₀).trans hvclose'
    have h2 : ‖fourierTransform μ v χ - fourierTransform μ v χ₀‖ ≤ r * I := by
      have hsub : ∫ x, v x * (conj (χ x : ℂ) - conj (χ₀ x : ℂ)) ∂μ
          = fourierTransform μ v χ - fourierTransform μ v χ₀ :=
        calc ∫ x, v x * (conj (χ x : ℂ) - conj (χ₀ x : ℂ)) ∂μ
            = ∫ x, (v x * conj (χ x : ℂ) - v x * conj (χ₀ x : ℂ)) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              ring
          _ = fourierTransform μ v χ - fourierTransform μ v χ₀ :=
              integral_sub (hvi.mul_conj_char μ χ) (hvi.mul_conj_char μ χ₀)
      have hIeq : r * I = ∫ x, r * ‖v x‖ ∂μ := (integral_const_mul _ _).symm
      rw [← hsub, hIeq]
      refine norm_integral_le_of_norm_le (hvi.norm.const_mul r)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      by_cases hx : x ∈ tsupport v
      · have hb : ‖conj (χ x : ℂ) - conj (χ₀ x : ℂ)‖ ≤ r := by
          rw [← map_sub, RCLike.norm_conj, PontryaginDual.norm_coe_sub_coe]
          exact (hχ x hx).le
        calc ‖v x‖ * ‖conj (χ x : ℂ) - conj (χ₀ x : ℂ)‖
            ≤ ‖v x‖ * r := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = r * ‖v x‖ := mul_comm _ _
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    have hrI : r * I < ε / 4 := by
      have hr2 : r ≤ ε / (4 * (I + 1)) := min_le_right _ _
      have h4 : r * I ≤ ε / (4 * (I + 1)) * I := mul_le_mul_of_nonneg_right hr2 hI0
      have h5 : ε / (4 * (I + 1)) * I < ε / 4 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      linarith
    have hsplit : fourierTransform μ f χ - fourierTransform μ f χ₀
        = (fourierTransform μ f χ - fourierTransform μ v χ) +
          ((fourierTransform μ v χ - fourierTransform μ v χ₀) +
            (fourierTransform μ v χ₀ - fourierTransform μ f χ₀)) := by ring
    calc ‖fourierTransform μ f χ - fourierTransform μ f χ₀‖
        = ‖(fourierTransform μ f χ - fourierTransform μ v χ) +
            ((fourierTransform μ v χ - fourierTransform μ v χ₀) +
              (fourierTransform μ v χ₀ - fourierTransform μ f χ₀))‖ := by rw [hsplit]
      _ ≤ ‖fourierTransform μ f χ - fourierTransform μ v χ‖ +
            (‖fourierTransform μ v χ - fourierTransform μ v χ₀‖ +
              ‖fourierTransform μ v χ₀ - fourierTransform μ f χ₀‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ < ε := by linarith
  exact key

/-! ### The Riemann–Lebesgue lemma -/

/-- **Riemann–Lebesgue lemma**: the Fourier transform of an integrable function vanishes at
infinity on the Pontryagin dual. -/
theorem tendsto_fourierTransform_cocompact (hf : Integrable f μ) :
    Tendsto (fourierTransform μ f) (cocompact (PontryaginDual G)) (nhds 0) := by
  refine (Filter.hasBasis_cocompact.tendsto_iff Metric.nhds_basis_closedBall).mpr
    fun ε hε => ?_
  have hδ₀pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  set F : Lp ℂ 1 μ := hf.toL1 f with hFdef
  have hcont : Continuous fun y : G => translateLp μ 1 y F :=
    continuous_translateLp μ 1 ENNReal.one_ne_top F
  set U : Set G := {y : G | ‖translateLp μ 1 y F - F‖ < ε * (Real.sqrt 2 / 2)} with hUdef
  have hUnhds : U ∈ nhds (1 : G) := by
    have h0 : Set.Iio (ε * (Real.sqrt 2 / 2))
        ∈ nhds ((fun y : G => ‖translateLp μ 1 y F - F‖) 1) := by
      have h1 : ‖translateLp μ 1 (1 : G) F - F‖ = 0 := by
        rw [translateLp_one, sub_self, norm_zero]
      simpa [h1] using Iio_mem_nhds (mul_pos hε hδ₀pos)
    exact ((hcont.sub continuous_const).norm.continuousAt).preimage_mem_nhds h0
  refine ⟨PontryaginDual.polar U, PontryaginDual.isCompact_polar hUnhds, fun χ hχ => ?_⟩
  rw [mem_closedBall_zero_iff]
  obtain ⟨y, hyU, hyarc⟩ : ∃ y ∈ U, χ y ∉ closure (Circle.centeredArc (π / 4)) := by
    by_contra hcon
    push Not at hcon
    exact hχ fun y hy => hcon y hy
  have harg : π / 4 ≤ |Complex.arg (χ y : ℂ)| := by
    by_contra hcon
    push Not at hcon
    exact hyarc ((Circle.mem_closure_centeredArc (by positivity)
      (by linarith [Real.pi_pos])).mpr hcon.le)
  have hchord : Real.sqrt 2 / 2 ≤ ‖(χ y : ℂ) - 1‖ :=
    Circle.sqrt_two_div_two_le_norm_coe_sub_one harg
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hft : Integrable (mtranslate y f) μ :=
    memLp_one_iff_integrable.mp (MemLp.mtranslate μ hf1 y)
  have hbridge : ∫ x, ‖mtranslate y f x - f x‖ ∂μ = ‖translateLp μ 1 y F - F‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have hc : ⇑F =ᵐ[μ] f := hf.coeFn_toL1
    have hd : mtranslate y ⇑F =ᵐ[μ] mtranslate y f :=
      (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp hc
    filter_upwards [Lp.coeFn_sub (translateLp μ 1 y F) F, coeFn_translateLp μ 1 y F,
      hd, hc] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
  have hyU' : ‖translateLp μ 1 y F - F‖ < ε * (Real.sqrt 2 / 2) := hyU
  have hlt : ‖fourierTransform μ (mtranslate y f) χ - fourierTransform μ f χ‖
      < ε * (Real.sqrt 2 / 2) :=
    calc ‖fourierTransform μ (mtranslate y f) χ - fourierTransform μ f χ‖
        ≤ ∫ x, ‖mtranslate y f x - f x‖ ∂μ := norm_fourierTransform_sub_le μ hft hf χ
      _ = ‖translateLp μ 1 y F - F‖ := hbridge
      _ < ε * (Real.sqrt 2 / 2) := hyU'
  have hconj : ‖conj ((χ y : Circle) : ℂ) - 1‖ = ‖(χ y : ℂ) - 1‖ := by
    rw [show conj ((χ y : Circle) : ℂ) - 1 = conj ((χ y : ℂ) - 1) by rw [map_sub, _root_.map_one],
      RCLike.norm_conj]
  have hmul : Real.sqrt 2 / 2 * ‖fourierTransform μ f χ‖ < ε * (Real.sqrt 2 / 2) :=
    calc Real.sqrt 2 / 2 * ‖fourierTransform μ f χ‖
        ≤ ‖(χ y : ℂ) - 1‖ * ‖fourierTransform μ f χ‖ :=
          mul_le_mul_of_nonneg_right hchord (norm_nonneg _)
      _ = ‖(conj ((χ y : Circle) : ℂ) - 1) * fourierTransform μ f χ‖ := by
          rw [norm_mul, hconj]
      _ = ‖fourierTransform μ (mtranslate y f) χ - fourierTransform μ f χ‖ := by
          rw [fourierTransform_mtranslate μ f y χ]
          congr 1
          ring
      _ < ε * (Real.sqrt 2 / 2) := hlt
  have hfinal : ‖fourierTransform μ f χ‖ < ε := by
    have h2 : Real.sqrt 2 / 2 * ‖fourierTransform μ f χ‖ < Real.sqrt 2 / 2 * ε := by
      linarith
    exact lt_of_mul_lt_mul_left h2 hδ₀pos.le
  exact hfinal.le

/-! ### Transforms of normalized bumps -/

/-- On a compact set of characters, all characters are uniformly close to `1` on a suitable
neighborhood of `1` in `G`. -/
private theorem exists_nhds_forall_norm_sub_one_le {K : Set (PontryaginDual G)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ χ ∈ K, ∀ x ∈ U, ‖(χ x : ℂ) - 1‖ ≤ ε := by
  obtain ⟨C, hCcomp, hCnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hrpos : 0 < min (ε / 2) π := lt_min (by linarith) Real.pi_pos
  set N : Set (PontryaginDual G) :=
    {ψ | ∀ x ∈ C, ‖(ψ x : ℂ) - 1‖ < min (ε / 2) π} with hNdef
  have hN : N ∈ nhds (1 : PontryaginDual G) :=
    PontryaginDual.eventually_uniform_arc hCcomp hrpos (min_le_right _ _)
  have hUχ : ∀ χ₀ : PontryaginDual G,
      (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N ∈ nhds χ₀ := by
    intro χ₀
    have hc : Continuous fun χ : PontryaginDual G => χ / χ₀ :=
      continuous_id.div' continuous_const
    have h1 : N ∈ nhds ((fun χ : PontryaginDual G => χ / χ₀) χ₀) := by
      simpa [div_self'] using hN
    exact hc.continuousAt.preimage_mem_nhds h1
  obtain ⟨t, -, hcover⟩ :=
    hK.elim_nhds_subcover (fun χ₀ => (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N)
      fun χ₀ _ => hUχ χ₀
  have hVmem : ∀ χ₀ : PontryaginDual G,
      {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2} ∈ nhds (1 : G) := by
    intro χ₀
    have hc : Continuous fun x : G => ‖(χ₀ x : ℂ) - 1‖ :=
      ((continuous_induced_dom.comp (map_continuous χ₀)).sub continuous_const).norm
    have h1 : Set.Iio (ε / 2) ∈ nhds ((fun x : G => ‖(χ₀ x : ℂ) - 1‖) 1) := by
      have h2 : ((χ₀ (1 : G) : Circle) : ℂ) = 1 := by rw [_root_.map_one, Circle.coe_one]
      simpa [h2] using Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)
    exact hc.continuousAt.preimage_mem_nhds h1
  refine ⟨C ∩ ⋂ χ₀ ∈ t, {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2},
    Filter.inter_mem hCnhds ((Filter.biInter_finset_mem t).mpr fun χ₀ _ => hVmem χ₀),
    fun χ hχK x hx => ?_⟩
  obtain ⟨hxC, hxV⟩ := hx
  obtain ⟨χ₀, hχ₀t, hχdiv⟩ : ∃ χ₀ ∈ t, χ / χ₀ ∈ N := by
    have h := hcover hχK
    simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using h
  have h1 : ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ ≤ ε / 2 := by
    rw [PontryaginDual.norm_coe_sub_coe]
    exact ((hχdiv x hxC).trans_le (min_le_left _ _)).le
  have h2 : ‖(χ₀ x : ℂ) - 1‖ ≤ ε / 2 := (Set.mem_iInter₂.mp hxV χ₀ hχ₀t).le
  calc ‖(χ x : ℂ) - 1‖
      = ‖((χ x : ℂ) - (χ₀ x : ℂ)) + ((χ₀ x : ℂ) - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ + ‖(χ₀ x : ℂ) - 1‖ := norm_add_le _ _
    _ ≤ ε := by linarith

/-- Uniform smallness of bump transforms: given a compact set `K` of characters and `ε > 0`,
there is a neighborhood `U` of `1` in `G` such that the Fourier transform of every
normalized bump supported in `U` is within `ε` of `1`, uniformly on `K`. -/
theorem exists_nhds_forall_bump_fourierTransform_close {K : Set (PontryaginDual G)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ h : G → ℝ, Continuous h → HasCompactSupport h →
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ∀ χ ∈ K, ‖fourierTransform μ (fun x => (h x : ℂ)) χ - 1‖ ≤ ε := by
  obtain ⟨U, hU, hUsmall⟩ := exists_nhds_forall_norm_sub_one_le hK hε
  refine ⟨U, hU, fun h hhc hhs hhpos hhsupp hhone χ hχK => ?_⟩
  have hhC : Continuous fun x : G => (h x : ℂ) := Complex.continuous_ofReal.comp hhc
  have hhCs : HasCompactSupport fun x : G => (h x : ℂ) :=
    hhs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hhCint : Integrable (fun x : G => (h x : ℂ)) μ :=
    hhC.integrable_of_hasCompactSupport hhCs
  have hhint : Integrable h μ := hhc.integrable_of_hasCompactSupport hhs
  have honeC : ∫ x, (h x : ℂ) ∂μ = 1 := by
    have hcast : ∫ x, (h x : ℂ) ∂μ = ((∫ x, h x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hcast, hhone, Complex.ofReal_one]
  have hsub : ∫ x, (h x : ℂ) * (conj (χ x : ℂ) - 1) ∂μ
      = fourierTransform μ (fun x => (h x : ℂ)) χ - 1 := by
    calc ∫ x, (h x : ℂ) * (conj (χ x : ℂ) - 1) ∂μ
        = ∫ x, ((h x : ℂ) * conj (χ x : ℂ) - (h x : ℂ)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          ring
      _ = (∫ x, (h x : ℂ) * conj (χ x : ℂ) ∂μ) - ∫ x, (h x : ℂ) ∂μ :=
          integral_sub (hhCint.mul_conj_char μ χ) hhCint
      _ = fourierTransform μ (fun x => (h x : ℂ)) χ - 1 := by
          rw [honeC]
          rfl
  rw [← hsub]
  have hpt : ∀ x, ‖(h x : ℂ) * (conj (χ x : ℂ) - 1)‖ ≤ ε * h x := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hhpos x)]
    by_cases hx : x ∈ tsupport h
    · have hb : ‖conj (χ x : ℂ) - 1‖ ≤ ε := by
        rw [show conj ((χ x : Circle) : ℂ) - 1 = conj ((χ x : ℂ) - 1) by
          rw [map_sub, _root_.map_one], RCLike.norm_conj]
        exact hUsmall χ hχK x (hhsupp hx)
      calc h x * ‖conj (χ x : ℂ) - 1‖
          ≤ h x * ε := mul_le_mul_of_nonneg_left hb (hhpos x)
        _ = ε * h x := mul_comm _ _
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  calc ‖∫ x, (h x : ℂ) * (conj (χ x : ℂ) - 1) ∂μ‖
      ≤ ∫ x, ε * h x ∂μ :=
        norm_integral_le_of_norm_le (hhint.const_mul ε) (Eventually.of_forall hpt)
    _ = ε := by rw [integral_const_mul, hhone, mul_one]

end Haar

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# The Gelfand spectrum of the convolution algebra `L¹(G)`

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
identifies the characters of the commutative Banach algebra `L1G μ` (convolution on `L¹`)
with the points of the Pontryagin dual, via the Fourier transform.

## Main definitions

* `L1G.fourier μ F`: the Fourier transform of an `L¹` class, a function on the dual group;
* `L1G.fourierC0 μ F`: the same, bundled in `C₀(PontryaginDual G, ℂ)` (continuity plus the
  Riemann–Lebesgue lemma);
* `L1G.fourierHom μ : L1G μ →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ)`: the Fourier transform as a
  homomorphism of non-unital star algebras;
* `L1G.translate μ a F`: left translation on `L1G μ`;
* `pairCLM μ h`: testing an `L¹` class against a continuous compactly supported function,
  as a continuous linear functional.

## Main results

* `L1G.fourier_mul`, `L1G.fourier_star`, `L1G.norm_fourier_apply_le`,
  `L1G.norm_fourierC0_le`: the algebraic and metric properties of the transform, obtained
  from the `C_c` identities of `Pontryagin.FourierTransform` by density;
* `toLpCc_mconv_eq_integral`: the Bochner-integral form of convolution,
  `class (f ⋆ g) = ∫ a, f a • Lₐ (class g) ∂μ`;
* `fourierTransform_separates`: distinct characters are separated by the Fourier transforms
  of `C_c` functions;
* `exists_fourierTransform_eq_one`: the Fourier transform does not vanish identically at any
  character (a normalized bump times the character transforms to `1`);
* `L1G.characterSpace_exists_char`: **every character of `L¹(G)` is given by a unique
  point of the Pontryagin dual**, `φ F = 𝓕F(χ)` — the translation-ratio argument.
-/


open Filter Function MeasureTheory Set Topology WeakDual WeakDual.CharacterSpace PontryaginDual
open scoped ComplexConjugate ENNReal ZeroAtInfty

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used pervasively to cross the definitional equality between the type synonym
-- `L1G μ` and `Lp ℂ 1 μ`, and to beta-reduce integrands.

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-! ### The Fourier transform on `L¹` classes -/

section FourierLp

/-- On a `C_c` class the Fourier transform is computed by the representative. -/
theorem fourierTransform_coeFn_toLpCc (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    fourierTransform μ ⇑(toLpCc μ f hfc hfs) = fourierTransform μ f :=
  fourierTransform_congr_ae (coeFn_toLpCc μ f hfc hfs)

/-- The Fourier transform at a fixed character is `1`-Lipschitz on `L¹`. -/
theorem norm_fourierTransform_coeFn_sub_le (F K : Lp ℂ 1 μ) (χ : PontryaginDual G) :
    ‖fourierTransform μ ⇑F χ - fourierTransform μ ⇑K χ‖ ≤ ‖F - K‖ :=
  (norm_fourierTransform_sub_le μ (L1.integrable_coeFn F) (L1.integrable_coeFn K) χ).trans
    (le_of_eq (norm_sub_eq_integral μ F K).symm)

/-- The Fourier transform at a fixed character is a continuous function of the `L¹` class. -/
theorem continuous_fourierTransform_coeFn (χ : PontryaginDual G) :
    Continuous fun F : Lp ℂ 1 μ => fourierTransform μ ⇑F χ :=
  (LipschitzWith.of_dist_le_mul fun F K => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_fourierTransform_coeFn_sub_le μ F K χ).continuous

namespace L1G

/-- The Fourier transform of an element of the convolution algebra `L1G μ`. -/
def fourier (F : L1G μ) : PontryaginDual G → ℂ :=
  fourierTransform μ ⇑(toLp μ F)

theorem fourier_def (F : L1G μ) (χ : PontryaginDual G) :
    fourier μ F χ = ∫ x, (toLp μ F : Lp ℂ 1 μ) x * conj (χ x : ℂ) ∂μ := rfl

/-- The Fourier transform of a `C_c` class is the Fourier transform of the representative. -/
theorem fourier_ofLp_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    fourier μ (ofLp μ (toLpCc μ f hfc hfs)) = fourierTransform μ f :=
  fourierTransform_coeFn_toLpCc μ f hfc hfs

/-- The trivial bound: the transform is dominated by the `L¹` norm. -/
theorem norm_fourier_apply_le (F : L1G μ) (χ : PontryaginDual G) :
    ‖fourier μ F χ‖ ≤ ‖F‖ :=
  (norm_fourierTransform_le μ _ χ).trans
    (le_of_eq ((L1.norm_eq_integral_norm (toLp μ F)).symm.trans (norm_toLp μ F)))

theorem fourier_add (F K : L1G μ) (χ : PontryaginDual G) :
    fourier μ (F + K) χ = fourier μ F χ + fourier μ K χ := by
  show fourierTransform μ ⇑(toLp μ F + toLp μ K) χ = _
  rw [fourierTransform_congr_ae (Lp.coeFn_add (toLp μ F) (toLp μ K)),
    fourierTransform_add μ (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  rfl

theorem fourier_smul (c : ℂ) (F : L1G μ) (χ : PontryaginDual G) :
    fourier μ (c • F) χ = c * fourier μ F χ := by
  show fourierTransform μ ⇑(c • toLp μ F) χ = _
  rw [fourierTransform_congr_ae (Lp.coeFn_smul c (toLp μ F)), fourierTransform_smul μ c]
  rfl

theorem fourier_zero (χ : PontryaginDual G) : fourier μ (0 : L1G μ) χ = 0 := by
  show fourierTransform μ ⇑(0 : Lp ℂ 1 μ) χ = 0
  rw [fourierTransform_congr_ae (Lp.coeFn_zero ℂ 1 μ), fourierTransform_apply]
  simp

/-- **Multiplicativity of the Fourier transform** on `L¹`, by density from
`fourierTransform_mconv`. -/
theorem fourier_mul (F K : L1G μ) (χ : PontryaginDual G) :
    fourier μ (F * K) χ = fourier μ F χ * fourier μ K χ := by
  have key : ∀ Fp Kp : Lp ℂ 1 μ,
      fourierTransform μ ⇑(mulCLM μ Fp Kp) χ
        = fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑Kp χ := by
    have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
        (Fp : Lp ℂ 1 μ),
        fourierTransform μ ⇑(mulCLM μ Fp (toLpCc μ g hgc hgs)) χ
          = fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑(toLpCc μ g hgc hgs) χ := by
      intro g hgc hgs
      refine funext_of_dense μ
        (fun Fp => fourierTransform μ ⇑(mulCLM μ Fp (toLpCc μ g hgc hgs)) χ)
        (fun Fp => fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑(toLpCc μ g hgc hgs) χ)
        ((continuous_fourierTransform_coeFn μ χ).comp
          ((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous)
        ((continuous_fourierTransform_coeFn μ χ).mul continuous_const) ?_
      intro f hfc hfs
      rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs,
        fourierTransform_coeFn_toLpCc μ (mconv μ f g) _ _,
        fourierTransform_coeFn_toLpCc μ f hfc hfs,
        fourierTransform_coeFn_toLpCc μ g hgc hgs,
        fourierTransform_mconv μ hfc hfs hgc hgs χ]
    intro Fp Kp
    refine funext_of_dense μ
      (fun Kp => fourierTransform μ ⇑(mulCLM μ Fp Kp) χ)
      (fun Kp => fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑Kp χ)
      ((continuous_fourierTransform_coeFn μ χ).comp (mulCLM μ Fp).continuous)
      (continuous_const.mul (continuous_fourierTransform_coeFn μ χ)) ?_ Kp
    intro g hgc hgs
    exact step1 g hgc hgs Fp
  exact key (toLp μ F) (toLp μ K)

/-- The Fourier transform intertwines the star involution and complex conjugation. -/
theorem fourier_star (F : L1G μ) (χ : PontryaginDual G) :
    fourier μ (star F) χ = conj (fourier μ F χ) := by
  show fourierTransform μ ⇑(L1star μ (toLp μ F)) χ = _
  rw [fourierTransform_congr_ae (coeFn_L1star μ (toLp μ F)),
    fourierTransform_mstar μ ⇑(toLp μ F) χ]
  rfl

theorem fourier_continuous (F : L1G μ) : Continuous (fourier μ F) :=
  continuous_fourierTransform μ (L1.integrable_coeFn (toLp μ F))

theorem fourier_zeroAtInfty (F : L1G μ) :
    Tendsto (fourier μ F) (cocompact (PontryaginDual G)) (nhds 0) :=
  tendsto_fourierTransform_cocompact μ (L1.integrable_coeFn (toLp μ F))

/-- The Fourier transform of an `L¹` class, as an element of `C₀(Ĝ, ℂ)`. -/
def fourierC0 (F : L1G μ) : C₀(PontryaginDual G, ℂ) where
  toFun := fourier μ F
  continuous_toFun := fourier_continuous μ F
  zero_at_infty' := fourier_zeroAtInfty μ F

@[simp]
theorem coe_fourierC0 (F : L1G μ) : ⇑(fourierC0 μ F) = fourier μ F := rfl

/-- The sup-norm of the bundled Fourier transform is at most the `L¹` norm. -/
theorem norm_fourierC0_le (F : L1G μ) : ‖fourierC0 μ F‖ ≤ ‖F‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr
    fun χ => norm_fourier_apply_le μ F χ

/-- **The Fourier transform as a homomorphism of non-unital star algebras**
`L¹(G) →⋆ₙₐ[ℂ] C₀(Ĝ, ℂ)`. -/
def fourierHom : L1G μ →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ) where
  toFun := fourierC0 μ
  map_smul' c F := by
    ext χ
    rw [ZeroAtInftyContinuousMap.smul_apply]
    exact fourier_smul μ c F χ
  map_zero' := by
    ext χ
    rw [ZeroAtInftyContinuousMap.zero_apply]
    exact fourier_zero μ χ
  map_add' F K := by
    ext χ
    rw [ZeroAtInftyContinuousMap.add_apply]
    exact fourier_add μ F K χ
  map_mul' F K := by
    ext χ
    rw [ZeroAtInftyContinuousMap.mul_apply]
    exact fourier_mul μ F K χ
  map_star' F := by
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    exact fourier_star μ F χ

@[simp]
theorem fourierHom_apply (F : L1G μ) : fourierHom μ F = fourierC0 μ F := rfl

end L1G

end FourierLp

/-! ### Translation on `L1G` -/

section TranslateL1

/-- Translation of a `C_c` class is the class of the translated representative. -/
theorem translateLp_toLpCc (a : G) (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    translateLp μ 1 a (toLpCc μ f hfc hfs)
      = toLpCc μ (mtranslate a f) (hfc.mtranslate a) (hfs.mtranslate a) := by
  refine Lp.ext ?_
  have h2 : mtranslate a ⇑(toLpCc μ f hfc hfs) =ᵐ[μ] mtranslate a f :=
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_toLpCc μ f hfc hfs)
  exact ((coeFn_translateLp μ 1 a _).trans h2).trans (coeFn_toLpCc μ _ _ _).symm

/-- Translation commutes with convolution in the first slot, by density from
`mtranslate_mconv`. -/
theorem translateLp_mulCLM (a : G) (F K : Lp ℂ 1 μ) :
    translateLp μ 1 a (mulCLM μ F K) = mulCLM μ (translateLp μ 1 a F) K := by
  have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      translateLp μ 1 a (mulCLM μ F (toLpCc μ g hgc hgs))
        = mulCLM μ (translateLp μ 1 a F) (toLpCc μ g hgc hgs) := by
    intro g hgc hgs
    refine funext_of_dense μ
      (fun F => translateLp μ 1 a (mulCLM μ F (toLpCc μ g hgc hgs)))
      (fun F => mulCLM μ (translateLp μ 1 a F) (toLpCc μ g hgc hgs))
      ((translateLp μ 1 a).continuous.comp
        ((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous)
      (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous.comp
        (translateLp μ 1 a).continuous) ?_
    intro f hfc hfs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs,
      translateLp_toLpCc μ a (mconv μ f g) _ _, translateLp_toLpCc μ a f hfc hfs,
      mulCLM_toLpCc μ (mtranslate a f) g _ _ hgc hgs]
    exact toLpCc_congr μ _ _ _ _ (mtranslate_mconv μ a f g)
  refine funext_of_dense μ
    (fun K => translateLp μ 1 a (mulCLM μ F K))
    (fun K => mulCLM μ (translateLp μ 1 a F) K)
    ((translateLp μ 1 a).continuous.comp (mulCLM μ F).continuous)
    ((mulCLM μ (translateLp μ 1 a F)).continuous) ?_ K
  intro g hgc hgs
  exact step1 g hgc hgs F

namespace L1G

/-- Left translation on the convolution algebra `L1G μ`. -/
def translate (a : G) (F : L1G μ) : L1G μ :=
  ofLp μ (translateLp μ 1 a (toLp μ F))

@[simp]
theorem toLp_translate (a : G) (F : L1G μ) :
    toLp μ (translate μ a F) = translateLp μ 1 a (toLp μ F) := rfl

@[simp]
theorem norm_translate (a : G) (F : L1G μ) : ‖translate μ a F‖ = ‖F‖ :=
  norm_translateLp μ 1 a (toLp μ F)

@[simp]
theorem translate_one (F : L1G μ) : translate μ 1 F = F :=
  congrArg (ofLp μ) (translateLp_one μ 1 (toLp μ F))

theorem translate_translate (a b : G) (F : L1G μ) :
    translate μ a (translate μ b F) = translate μ (a * b) F :=
  (congrArg (ofLp μ) (translateLp_mul μ 1 a b (toLp μ F))).symm

theorem continuous_translate (F : L1G μ) : Continuous fun a : G => translate μ a F :=
  continuous_translateLp μ 1 ENNReal.one_ne_top (toLp μ F)

/-- Translation commutes with multiplication in `L1G μ`. -/
theorem translate_mul (a : G) (F K : L1G μ) :
    translate μ a (F * K) = translate μ a F * K :=
  congrArg (ofLp μ) (translateLp_mulCLM μ a (toLp μ F) (toLp μ K))

end L1G

end TranslateL1

/-! ### The Bochner-integral form of convolution -/

section VectorConvolution

/-- The vector-valued integrand `a ↦ f a • Lₐ K` is integrable for `f` continuous compactly
supported. -/
theorem integrable_smul_translateLp (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (K : Lp ℂ 1 μ) :
    Integrable (fun a => f a • translateLp μ 1 a K) μ := by
  have hc : Continuous fun a => f a • translateLp μ 1 a K :=
    hfc.smul (continuous_translateLp μ 1 ENNReal.one_ne_top K)
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact hfs
    fun a ha => subset_tsupport f ?_
  simp only [mem_support] at ha ⊢
  intro hfa
  exact ha (by rw [hfa, zero_smul])

/-- The product of the coeFn of an `L¹` class with a `C_c` function is integrable. -/
theorem integrable_coeFn_mul_of_cc (u : Lp ℂ 1 μ) {h : G → ℂ} (hhc : Continuous h)
    (hhs : HasCompactSupport h) : Integrable (fun x => u x * h x) μ := by
  obtain ⟨C, hC⟩ := hhc.bounded_above_of_compact_support hhs
  exact (L1.integrable_coeFn u).mul_bdd hhc.aestronglyMeasurable (Eventually.of_forall hC)

/-- Testing an `L¹` class against a continuous compactly supported function, as a continuous
linear functional. -/
def pairCLM (h : G → ℂ) (hhc : Continuous h) (hhs : HasCompactSupport h) :
    Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u : Lp ℂ 1 μ => ∫ x, u x * h x ∂μ
      map_add' := fun u v => by
        rw [← integral_add (integrable_coeFn_mul_of_cc μ u hhc hhs)
          (integrable_coeFn_mul_of_cc μ v hhc hhs)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (by
      obtain ⟨C, hC⟩ := hhc.bounded_above_of_compact_support hhs
      refine ⟨C, fun u => ?_⟩
      calc ‖∫ x, u x * h x ∂μ‖
          ≤ ∫ x, ‖u x‖ * C ∂μ := by
            refine norm_integral_le_of_norm_le
              (((L1.integrable_coeFn u).norm).mul_const C)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
        _ = C * ‖u‖ := by
            rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm])

@[simp]
theorem pairCLM_apply (h : G → ℂ) (hhc : Continuous h) (hhs : HasCompactSupport h)
    (u : Lp ℂ 1 μ) : pairCLM μ h hhc hhs u = ∫ x, u x * h x ∂μ := rfl

/-- **The Bochner-integral form of convolution**: for continuous compactly supported `f`, `g`,
the `L¹` class of `f ⋆ g` is the vector integral `∫ a, f a • Lₐ (class g) ∂μ`. -/
theorem toLpCc_mconv_eq_integral (f g : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hgc : Continuous g) (hgs : HasCompactSupport g) :
    toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
      = ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ := by
  have hΦi : Integrable (fun a => f a • translateLp μ 1 a (toLpCc μ g hgc hgs)) μ :=
    integrable_smul_translateLp μ f hfc hfs _
  -- the pointwise description of the integrand
  have hΦcoe : ∀ a : G,
      ⇑(f a • translateLp μ 1 a (toLpCc μ g hgc hgs)) =ᵐ[μ] fun x => f a * g (a⁻¹ * x) := by
    intro a
    rw [translateLp_toLpCc μ a g hgc hgs]
    filter_upwards [Lp.coeFn_smul (f a)
        (toLpCc μ (mtranslate a g) (hgc.mtranslate a) (hgs.mtranslate a)),
      coeFn_toLpCc μ (mtranslate a g) (hgc.mtranslate a) (hgs.mtranslate a)] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2]
    simp [mtranslate_apply, smul_eq_mul]
  rw [← sub_eq_zero]
  -- test the difference against arbitrary C_c functions
  have htest : ∀ h : G → ℂ, Continuous h → HasCompactSupport h →
      ∫ x, (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
        - ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ : Lp ℂ 1 μ) x * h x ∂μ = 0 := by
    intro h hhc hhs
    have hDpair : ∫ x, (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
          - ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ : Lp ℂ 1 μ) x * h x ∂μ
        = pairCLM μ h hhc hhs
            (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs))
          - pairCLM μ h hhc hhs (∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ) := by
      rw [← map_sub]
      rfl
    -- the left pairing is the double integral in one order
    have hL : pairCLM μ h hhc hhs
        (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs))
        = ∫ x, mconv μ f g x * h x ∂μ := by
      rw [pairCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs)
        (hfs.mconv μ hgs)] with x hx
      rw [hx]
    -- the right pairing is the double integral in the other order
    have hR : pairCLM μ h hhc hhs (∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ)
        = ∫ a, ∫ x, f a * g (a⁻¹ * x) * h x ∂μ ∂μ := by
      rw [← ContinuousLinearMap.integral_comp_comm (pairCLM μ h hhc hhs) hΦi]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      show pairCLM μ h hhc hhs (f a • translateLp μ 1 a (toLpCc μ g hgc hgs))
          = ∫ x, f a * g (a⁻¹ * x) * h x ∂μ
      rw [pairCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [hΦcoe a] with x hx
      rw [hx]
    -- Fubini for the jointly continuous compactly supported kernel
    have hkc : Continuous (uncurry fun x a : G => f a * g (a⁻¹ * x) * h x) :=
      (mconv_kernel_continuous hfc hgc).mul (hhc.comp continuous_fst)
    have hks : HasCompactSupport (uncurry fun x a : G => f a * g (a⁻¹ * x) * h x) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((hfs.isCompact.mul hgs.isCompact).prod hfs.isCompact) fun p hp => ?_
      have hp' : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
      exact mconv_kernel_support_subset hp'
    have hswap : ∫ x, mconv μ f g x * h x ∂μ
        = ∫ a, ∫ x, f a * g (a⁻¹ * x) * h x ∂μ ∂μ :=
      calc ∫ x, mconv μ f g x * h x ∂μ
          = ∫ x, ∫ a, f a * g (a⁻¹ * x) * h x ∂μ ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            exact (integral_mul_const _ _).symm
        _ = ∫ a, ∫ x, f a * g (a⁻¹ * x) * h x ∂μ ∂μ :=
            integral_integral_swap_of_hasCompactSupport hkc hks
    rw [hDpair, hL, hR, hswap, sub_self]
  have hae : ⇑(toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
      - ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ : Lp ℂ 1 μ) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_mul_eq_zero (L1.integrable_coeFn _) htest
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 1 μ).symm)

end VectorConvolution

/-! ### Separation and non-vanishing of `C_c` transforms -/

section Separation

/-- **Fourier transforms of `C_c` functions separate characters.** -/
theorem _root_.PontryaginDual.fourierTransform_separates {χ χ' : PontryaginDual G} (hne : χ ≠ χ') :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      fourierTransform μ f χ ≠ fourierTransform μ f χ' := by
  -- a point where the characters differ, and the difference of conjugates
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, χ x₀ ≠ χ' x₀ := by
    by_contra hcon
    push Not at hcon
    exact hne (PontryaginDual.ext hcon)
  have hucont : Continuous fun x : G => conj (χ x : ℂ) - conj ((χ' x : Circle) : ℂ) :=
    (Complex.continuous_conj.comp (continuous_induced_dom.comp (map_continuous χ))).sub
      (Complex.continuous_conj.comp (continuous_induced_dom.comp (map_continuous χ')))
  have hu0 : conj (χ x₀ : ℂ) - conj ((χ' x₀ : Circle) : ℂ) ≠ 0 := by
    refine sub_ne_zero.mpr fun heq => hx₀ (Circle.coe_injective ?_)
    have h1 := congrArg (starRingEnd ℂ) heq
    simpa using h1
  set u : G → ℂ := fun x => conj (χ x : ℂ) - conj ((χ' x : Circle) : ℂ) with hu
  have hpos : 0 < ‖u x₀‖ := norm_pos_iff.mpr hu0
  -- a neighborhood of `x₀` where `u` is within `‖u x₀‖ / 2` of `u x₀`
  have hV : {x : G | ‖u x - u x₀‖ < ‖u x₀‖ / 2} ∈ nhds x₀ := by
    have hc : Continuous fun x => ‖u x - u x₀‖ := (hucont.sub continuous_const).norm
    have h0 : Set.Iio (‖u x₀‖ / 2) ∈ nhds ((fun x => ‖u x - u x₀‖) x₀) := by
      simpa using Iio_mem_nhds (half_pos hpos)
    exact hc.continuousAt.preimage_mem_nhds h0
  -- a normalized bump at `x₀`
  have hU : (fun y : G => x₀ * y) ⁻¹' {x : G | ‖u x - u x₀‖ < ‖u x₀‖ / 2}
      ∈ nhds (1 : G) := by
    refine ((continuous_const.mul continuous_id).continuousAt
      (x := (1 : G))).preimage_mem_nhds ?_
    simpa using hV
  obtain ⟨h₀, hh₀c, hh₀s, hh₀0, hh₀supp, hh₀int⟩ := exists_normalized_bump μ _ hU
  have hψc : Continuous (mtranslate x₀ h₀) := hh₀c.mtranslate x₀
  have hψs : HasCompactSupport (mtranslate x₀ h₀) := hh₀s.mtranslate x₀
  have hψ0 : ∀ x, 0 ≤ mtranslate x₀ h₀ x := fun x => hh₀0 _
  have hψint : ∫ x, mtranslate x₀ h₀ x ∂μ = 1 := by
    rw [integral_mtranslate μ x₀ h₀]
    exact hh₀int
  have hψsupp : tsupport (mtranslate x₀ h₀) ⊆ {x : G | ‖u x - u x₀‖ < ‖u x₀‖ / 2} := by
    rw [tsupport_mtranslate x₀ h₀]
    rintro z ⟨y, hy, rfl⟩
    simpa [smul_eq_mul] using hh₀supp hy
  -- the complex bump
  have hψcc : Continuous fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hψc
  have hψcs : HasCompactSupport fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ) :=
    hψs.comp_left Complex.ofReal_zero
  have hψci : Integrable (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ)) μ :=
    hψcc.integrable_of_hasCompactSupport hψcs
  have hψcint : ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) ∂μ = 1 := by
    rw [show ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) ∂μ
        = ((∫ x, mtranslate x₀ h₀ x ∂μ : ℝ) : ℂ) from integral_ofReal, hψint,
      Complex.ofReal_one]
  refine ⟨fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ), hψcc, hψcs, ?_⟩
  -- the difference of transforms is `∫ ψ·u`
  have hdiff : fourierTransform μ (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ)) χ
      - fourierTransform μ (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ)) χ'
      = ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ := by
    rw [fourierTransform_apply, fourierTransform_apply,
      ← integral_sub (hψci.mul_conj_char μ χ) (hψci.mul_conj_char μ χ')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [hu]
    ring
  -- `∫ ψ·u` stays close to `u x₀`
  have hubdd : ∀ x, ‖u x‖ ≤ 2 := fun x => by
    rw [hu]
    calc ‖conj (χ x : ℂ) - conj ((χ' x : Circle) : ℂ)‖
        ≤ ‖conj (χ x : ℂ)‖ + ‖conj ((χ' x : Circle) : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          rw [RCLike.norm_conj, RCLike.norm_conj, Circle.norm_coe, Circle.norm_coe]
          norm_num
  have hψui : Integrable (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x) μ :=
    hψci.mul_bdd hucont.aestronglyMeasurable (Eventually.of_forall hubdd)
  have hconst : ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x₀ ∂μ = u x₀ := by
    rw [integral_mul_const, hψcint, one_mul]
  have hsub : (∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ) - u x₀
      = ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x
          - ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x₀ ∂μ := by
    rw [integral_sub hψui (hψci.mul_const (u x₀)), hconst]
  have hclose : ‖(∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ) - u x₀‖ ≤ ‖u x₀‖ / 2 := by
    rw [hsub]
    have hpt : ∀ x, ‖((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x
        - ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x₀‖ ≤ mtranslate x₀ h₀ x * (‖u x₀‖ / 2) := by
      intro x
      rw [← mul_sub, norm_mul]
      have hn : ‖((mtranslate x₀ h₀ x : ℝ) : ℂ)‖ = mtranslate x₀ h₀ x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 x)]
      rw [hn]
      by_cases hx : x ∈ tsupport (mtranslate x₀ h₀)
      · exact mul_le_mul_of_nonneg_left (hψsupp hx).le (hψ0 x)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    refine (norm_integral_le_of_norm_le
      ((hψc.integrable_of_hasCompactSupport hψs).mul_const _)
      (Eventually.of_forall hpt)).trans ?_
    rw [integral_mul_const, hψint, one_mul]
  -- conclude
  intro heq
  have hzero : ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ = 0 := by
    rw [← hdiff, heq, sub_self]
  rw [hzero, zero_sub, norm_neg] at hclose
  linarith

/-- **Non-vanishing**: at every character `χ` there is a `C_c` function whose Fourier
transform equals `1` at `χ` (a normalized bump times the character). -/
theorem _root_.PontryaginDual.exists_fourierTransform_eq_one (χ : PontryaginDual G) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ fourierTransform μ f χ = 1 := by
  obtain ⟨h₀, hc, hs, h0, -, hint⟩ := exists_normalized_bump μ Set.univ Filter.univ_mem
  refine ⟨fun x => ((h₀ x : ℝ) : ℂ) * (χ x : ℂ),
    (Complex.continuous_ofReal.comp hc).mul
      (continuous_induced_dom.comp (map_continuous χ)),
    (hs.comp_left Complex.ofReal_zero).mul_right, ?_⟩
  rw [fourierTransform_apply]
  calc ∫ x, ((h₀ x : ℝ) : ℂ) * (χ x : ℂ) * conj (χ x : ℂ) ∂μ
      = ∫ x, ((h₀ x : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ((h₀ x : ℝ) : ℂ) * (χ x : ℂ) * conj (χ x : ℂ) = ((h₀ x : ℝ) : ℂ)
        rw [mul_assoc, Complex.mul_conj, Circle.normSq_coe]
        simp
    _ = 1 := by
        rw [show ∫ x, ((h₀ x : ℝ) : ℂ) ∂μ = ((∫ x, h₀ x ∂μ : ℝ) : ℂ) from integral_ofReal,
          hint, Complex.ofReal_one]

end Separation

/-! ### The character space of `L¹(G)` -/

section CharacterSpace

namespace L1G

/-- **Classification of the characters of `L¹(G)`**: every character `φ` of the convolution
algebra is evaluation of the Fourier transform at a unique character `χ` of `G`,
`φ F = 𝓕F(χ)`.  The proof is the translation-ratio argument: `q a := φ(Lₐ G₀) / φ(G₀)` is a
bounded continuous multiplicative function of modulus one, hence the conjugate of a character
of `G`, and the Bochner-integral form of convolution identifies `φ` with integration against
`q` on `C_c`; density does the rest. -/
theorem characterSpace_exists_char (φ : characterSpace ℂ (L1G μ)) :
    ∃! χ : PontryaginDual G, ∀ F : L1G μ, φ F = fourier μ F χ := by
  have hφcont : Continuous (⇑φ : L1G μ → ℂ) := map_continuous φ
  -- Step 0: a C_c class on which φ does not vanish
  obtain ⟨g₀, hg₀c, hg₀s, hG₀⟩ :
      ∃ (g₀ : G → ℂ) (hc : Continuous g₀) (hs : HasCompactSupport g₀),
        φ (ofLp μ (toLpCc μ g₀ hc hs)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine φ.prop.1 (DFunLike.ext _ _ fun F => ?_)
    have h1 := funext_of_dense μ (fun Fp => φ (ofLp μ Fp)) (fun _ => 0)
      hφcont continuous_const (fun f hfc hfs => hcon f hfc hfs) (toLp μ F)
    exact h1
  set G₀ : L1G μ := ofLp μ (toLpCc μ g₀ hg₀c hg₀s) with hG₀def
  -- Step 1: the translation ratio and its multiplicativity
  set q : G → ℂ := fun a => φ (translate μ a G₀) / φ G₀ with hq
  have hkey : ∀ (a : G) (F : L1G μ), φ (translate μ a F) = q a * φ F := by
    intro a F
    have h1 : φ (translate μ a (F * G₀)) = φ (translate μ a F) * φ G₀ := by
      rw [translate_mul μ a F G₀, _root_.map_mul φ]
    have h2 : φ (translate μ a (F * G₀)) = φ (translate μ a G₀) * φ F := by
      rw [mul_comm F G₀, translate_mul μ a G₀ F, _root_.map_mul φ]
    have h3 : φ (translate μ a F) * φ G₀ = φ (translate μ a G₀) * φ F := h1.symm.trans h2
    simp only [hq]
    field_simp
    linear_combination h3
  have hq1 : q 1 = 1 := by
    simp only [hq]
    rw [translate_one μ G₀, div_self hG₀]
  have hqmul : ∀ a b : G, q (a * b) = q a * q b := by
    intro a b
    have h2 : φ (translate μ (a * b) G₀) = q a * q b * φ G₀ := by
      rw [← translate_translate μ a b G₀, hkey a (translate μ b G₀), hkey b G₀]
      ring
    have h3 : q (a * b) * φ G₀ = q a * q b * φ G₀ := by
      rw [← hkey (a * b) G₀, h2]
    exact mul_right_cancel₀ hG₀ h3
  have hqcont : Continuous q := by
    simp only [hq]
    exact (hφcont.comp (continuous_translate μ G₀)).div_const _
  -- Step 2: boundedness forces modulus one
  have hqbdd : ∀ a : G, ‖q a‖ ≤ ‖toCLM φ‖ * ‖G₀‖ / ‖φ G₀‖ := by
    intro a
    have h1 : ‖φ (translate μ a G₀)‖ ≤ ‖toCLM φ‖ * ‖G₀‖ := by
      have h2 := (toCLM φ).le_opNorm (translate μ a G₀)
      rwa [coe_toCLM, norm_translate] at h2
    simp only [hq]
    rw [norm_div]
    gcongr
  have hqpow : ∀ (a : G) (n : ℕ), q (a ^ n) = q a ^ n := by
    intro a n
    induction n with
    | zero => simpa using hq1
    | succ n ih => rw [pow_succ, pow_succ, ← ih, ← hqmul]
  have hqle : ∀ a : G, ‖q a‖ ≤ 1 := by
    intro a
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖toCLM φ‖ * ‖G₀‖ / ‖φ G₀‖) hlt
    have h1 : ‖q (a ^ n)‖ ≤ ‖toCLM φ‖ * ‖G₀‖ / ‖φ G₀‖ := hqbdd (a ^ n)
    rw [hqpow a n, norm_pow] at h1
    exact absurd h1 (not_le.mpr hn)
  have hqinv : ∀ a : G, q a * q a⁻¹ = 1 := by
    intro a
    rw [← hqmul, mul_inv_cancel]
    exact hq1
  have hqnorm : ∀ a : G, ‖q a‖ = 1 := by
    intro a
    refine le_antisymm (hqle a) ?_
    have h1 : ‖q a‖ * ‖q a⁻¹‖ = 1 := by rw [← norm_mul, hqinv a, norm_one]
    nlinarith [hqle a⁻¹, norm_nonneg (q a), norm_nonneg (q a⁻¹)]
  -- Step 3: the character of `G` given by `conj ∘ q`
  set χ : PontryaginDual G :=
    { toFun := fun x => ⟨conj (q x), mem_sphere_zero_iff_norm.mpr
        (by rw [RCLike.norm_conj]; exact hqnorm x)⟩
      map_one' := Circle.ext (show conj (q 1) = 1 by rw [hq1, _root_.map_one])
      map_mul' := fun x y => Circle.ext
        (show conj (q (x * y)) = conj (q x) * conj (q y) by rw [hqmul, _root_.map_mul])
      continuous_toFun := Continuous.subtype_mk
        (Complex.continuous_conj.comp hqcont) _ } with hχ
  have hχconj : ∀ x : G, conj ((χ x : Circle) : ℂ) = q x := fun x => by
    simp only [hχ]
    exact Complex.conj_conj (q x)
  -- Step 4: `φ` is integration against `q` on `C_c`
  have hrep : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      φ (ofLp μ (toLpCc μ f hfc hfs)) = fourierTransform μ f χ := by
    intro f hfc hfs
    have hΦi : Integrable (fun a => f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s)) μ :=
      integrable_smul_translateLp μ f hfc hfs _
    have hkey2 := congrArg (⇑(toCLM φ))
      (toLpCc_mconv_eq_integral μ f g₀ hfc hfs hg₀c hg₀s)
    -- the left side is `φ(F_f) · φ(G₀)`
    have h1 : ofLp μ (toLpCc μ (mconv μ f g₀) (hfc.mconv μ hfs hg₀c hg₀s)
        (hfs.mconv μ hg₀s)) = ofLp μ (toLpCc μ f hfc hfs) * G₀ :=
      (congrArg (ofLp μ) (mulCLM_toLpCc μ f g₀ hfc hfs hg₀c hg₀s)).symm
    have hL : toCLM φ (toLpCc μ (mconv μ f g₀) (hfc.mconv μ hfs hg₀c hg₀s)
        (hfs.mconv μ hg₀s)) = φ (ofLp μ (toLpCc μ f hfc hfs)) * φ G₀ := by
      show φ (ofLp μ (toLpCc μ (mconv μ f g₀) _ _)) = _
      rw [h1, _root_.map_mul φ]
    -- the right side is `(∫ f·q) · φ(G₀)`
    have hpt : ∀ a : G, toCLM φ (f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s))
        = f a * q a * φ G₀ := by
      intro a
      have h4 : toCLM φ (f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s))
          = φ (f a • translate μ a G₀) := rfl
      rw [h4, map_smul φ, hkey a G₀, smul_eq_mul]
      ring
    have hR : toCLM φ (∫ a, f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s) ∂μ)
        = (∫ a, f a * q a ∂μ) * φ G₀ := by
      rw [← ContinuousLinearMap.integral_comp_comm (toCLM φ) hΦi,
        integral_congr_ae (Eventually.of_forall hpt), integral_mul_const]
    have hEq : φ (ofLp μ (toLpCc μ f hfc hfs)) * φ G₀ = (∫ a, f a * q a ∂μ) * φ G₀ := by
      rw [← hL, ← hR]
      exact hkey2
    have hφf : φ (ofLp μ (toLpCc μ f hfc hfs)) = ∫ a, f a * q a ∂μ :=
      mul_right_cancel₀ hG₀ hEq
    rw [hφf, fourierTransform_apply]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    show f a * q a = f a * conj ((χ a : Circle) : ℂ)
    rw [hχconj a]
  -- Step 5: density extends the representation to all of L¹
  have hall : ∀ F : L1G μ, φ F = fourier μ F χ := fun F =>
    funext_of_dense μ (fun Fp => φ (ofLp μ Fp)) (fun Fp => fourierTransform μ ⇑Fp χ)
      hφcont (continuous_fourierTransform_coeFn μ χ)
      (fun f hfc hfs => by
        rw [fourierTransform_coeFn_toLpCc μ f hfc hfs]
        exact hrep f hfc hfs) (toLp μ F)
  -- uniqueness, by separation
  refine ⟨χ, hall, ?_⟩
  intro χ' hχ'
  by_contra hne
  obtain ⟨f, hfc, hfs, hsep⟩ := fourierTransform_separates μ hne
  have h1 : fourierTransform μ f χ' = fourierTransform μ f χ := by
    have e1 := (hχ' (ofLp μ (toLpCc μ f hfc hfs))).symm.trans
      (hall (ofLp μ (toLpCc μ f hfc hfs)))
    rwa [fourier_ofLp_toLpCc μ f hfc hfs] at e1
  exact hsep h1

end L1G

end CharacterSpace

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# The spectrum of `L¹(G)` elements through the unitization

This file transfers the character classification of `Pontryagin.Spectrum` to the unital
commutative Banach algebra `WithLp 1 (Unitization ℂ (L1G μ))` (the unitization of the
convolution algebra with the `L¹` product norm), and extracts the spectral-radius facts
in the exact shape consumed by the Bochner layer.

## Main definitions

* `L1G.unitizationInrCLM μ : L1G μ →L[ℂ] WithLp 1 (Unitization ℂ (L1G μ))`: the isometric
  inclusion, as a continuous linear map;
* `L1G.npow μ F n`: the convolution power `F^(n+1)` (the non-unital algebra `L1G μ` has no
  `Monoid` structure, hence no `^`).

## Main results

* `L1G.spectrum_unitization_subset`: the spectrum of `F` in the unitization is contained in
  `{0} ∪ range (𝓕F)` — every unital character either kills `L¹(G)` (the augmentation) or
  restricts to a character of `L¹(G)`, which is evaluation of the Fourier transform by
  `L1G.characterSpace_exists_char`;
* `L1G.spectralRadius_unitization_le`: a uniform bound `‖𝓕F‖_∞ ≤ C` bounds the spectral
  radius by `C`;
* `L1G.exists_norm_npow_rpow_le`: the Gelfand-formula consequence
  `‖F^(n+1)‖^(1/(n+1)) ≤ C + ε` for `n` large, ready for the Cauchy–Schwarz iteration of
  the Bochner layer.
-/


open Filter Function MeasureTheory Set Topology WeakDual WeakDual.CharacterSpace
open scoped ComplexConjugate ENNReal NNReal

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used pervasively to cross the definitional equality between the type synonym
-- `L1G μ` and `Lp ℂ 1 μ`.

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

namespace L1G

/-! ### The unitization as a commutative Banach algebra -/

/-- The `L¹`-unitization of the commutative algebra `L1G μ` is a normed **commutative**
ring: commutativity is transported from `Unitization.instCommRing` through the `WithLp`
type synonym. -/
noncomputable instance : NormedCommRing (WithLp 1 (Unitization ℂ (L1G μ))) :=
  { (inferInstance : NormedRing (WithLp 1 (Unitization ℂ (L1G μ)))) with
    mul_comm := fun x y => by
      rw [WithLp.ext_iff, WithLp.unitization_mul, WithLp.unitization_mul]
      exact mul_comm _ _ }

/-- The isometric inclusion of `L¹(G)` into its `L¹`-normed unitization, as a continuous
linear map. -/
def unitizationInrCLM : L1G μ →L[ℂ] WithLp 1 (Unitization ℂ (L1G μ)) :=
  LinearMap.mkContinuous
    ((WithLp.linearEquiv 1 ℂ (Unitization ℂ (L1G μ))).symm.toLinearMap.comp
      (Unitization.inrHom ℂ ℂ (L1G μ)))
    1
    (fun x => by
      rw [one_mul]
      exact le_of_eq (WithLp.unitization_norm_inr x))

@[simp]
theorem unitizationInrCLM_apply (x : L1G μ) :
    unitizationInrCLM μ x = WithLp.toLp 1 (x : Unitization ℂ (L1G μ)) := rfl

/-- The inclusion into the unitization is multiplicative. -/
theorem toLp_inr_mul (x y : L1G μ) :
    WithLp.toLp 1 ((x : Unitization ℂ (L1G μ))) * WithLp.toLp 1 ((y : Unitization ℂ (L1G μ)))
      = WithLp.toLp 1 (((x * y : L1G μ) : Unitization ℂ (L1G μ))) := by
  rw [WithLp.ext_iff, WithLp.unitization_mul]
  exact (Unitization.inr_mul ℂ x y).symm

/-! ### Convolution powers -/

/-- Iterated convolution powers of an element of the non-unital algebra `L1G μ`:
`npow μ F n = F^(n+1)`.  (The non-unital algebra has no `Monoid` structure, hence no `^`.) -/
def npow (F : L1G μ) : ℕ → L1G μ
  | 0 => F
  | n + 1 => F * npow F n

@[simp]
theorem npow_zero (F : L1G μ) : npow μ F 0 = F := rfl

@[simp]
theorem npow_succ (F : L1G μ) (n : ℕ) : npow μ F (n + 1) = F * npow μ F n := rfl

/-- Convolution powers agree with monoid powers in the unitization: the image of
`npow μ F n` is `(inr F)^(n+1)`. -/
theorem toLp_inr_npow (F : L1G μ) (n : ℕ) :
    WithLp.toLp 1 ((npow μ F n : L1G μ) : Unitization ℂ (L1G μ))
      = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1) := by
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih =>
    calc WithLp.toLp 1 ((npow μ F (n + 1) : L1G μ) : Unitization ℂ (L1G μ))
        = WithLp.toLp 1 (((F * npow μ F n : L1G μ) : Unitization ℂ (L1G μ))) := rfl
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))
            * WithLp.toLp 1 ((npow μ F n : L1G μ) : Unitization ℂ (L1G μ)) :=
          (toLp_inr_mul μ F (npow μ F n)).symm
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))
            * WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1) := by rw [ih]
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1 + 1) :=
          (pow_succ' _ _).symm

/-! ### The spectrum through the character classification -/

/-- **The spectrum of an `L¹` element in the unitization** is contained in
`{0} ∪ range (𝓕F)`: a unital character of the unitization either kills all of `L¹(G)`
(the augmentation character, giving the value `0`) or restricts to a character of
`L¹(G)`, which is evaluation of the Fourier transform at a point of the dual group. -/
theorem spectrum_unitization_subset (F : L1G μ) :
    spectrum ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      ⊆ insert (0 : ℂ) (Set.range (fourier μ F)) := by
  intro z hz
  obtain ⟨Φ, hΦ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
  by_cases hψ0 : ∀ x : L1G μ, Φ (WithLp.toLp 1 ((x : Unitization ℂ (L1G μ)))) = 0
  · refine Set.mem_insert_iff.mpr (Or.inl ?_)
    rw [← hΦ]
    exact hψ0 F
  · push Not at hψ0
    obtain ⟨x₀, hx₀⟩ := hψ0
    -- the restriction of `Φ` to `L¹(G)` is a character of `L¹(G)`
    set ψ : L1G μ →L[ℂ] ℂ := (toCLM Φ).comp (unitizationInrCLM μ) with hψdef
    have hψapply : ∀ x : L1G μ,
        ψ x = Φ (WithLp.toLp 1 ((x : Unitization ℂ (L1G μ)))) := fun x => rfl
    have hψne : ψ ≠ 0 := fun h => hx₀ (by rw [← hψapply x₀, h]; simp)
    have hψmul : ∀ x y : L1G μ, ψ (x * y) = ψ x * ψ y := by
      intro x y
      rw [hψapply, hψapply, hψapply, ← toLp_inr_mul μ x y]
      exact map_mul Φ _ _
    obtain ⟨χ, hχ, -⟩ := characterSpace_exists_char μ
      (⟨ψ, hψne, hψmul⟩ : characterSpace ℂ (L1G μ))
    refine Set.mem_insert_iff.mpr (Or.inr ⟨χ, ?_⟩)
    rw [← hΦ, ← hψapply F]
    exact (hχ F).symm

/-- A uniform bound on the Fourier transform bounds the spectral radius in the
unitization. -/
theorem spectralRadius_unitization_le (F : L1G μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ χ : PontryaginDual G, ‖fourier μ F χ‖ ≤ C) :
    spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))) ≤ ENNReal.ofReal C := by
  show (⨆ z ∈ spectrum ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))), (‖z‖₊ : ℝ≥0∞))
      ≤ ENNReal.ofReal C
  refine iSup₂_le fun z hz => ?_
  rcases Set.mem_insert_iff.mp (spectrum_unitization_subset μ F hz) with rfl | ⟨χ, rfl⟩
  · simp
  · have h1 : ‖fourier μ F χ‖₊ ≤ C.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal C hC]
      exact h χ
    calc (‖fourier μ F χ‖₊ : ℝ≥0∞) ≤ (C.toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
      _ = ENNReal.ofReal C := rfl

/-- **Gelfand-formula consumer lemma.**  If `‖𝓕F‖ ≤ C` pointwise on the dual group, then
for every `ε > 0` the convolution powers eventually satisfy
`‖F^(n+1)‖^(1/(n+1)) ≤ C + ε`.  This is the only spectral input the Bochner layer needs;
the unitization does not appear in the statement. -/
theorem exists_norm_npow_rpow_le (F : L1G μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ χ : PontryaginDual G, ‖fourier μ F χ‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖npow μ F n‖ ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤ C + ε := by
  have hsr : spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      ≤ ENNReal.ofReal C := spectralRadius_unitization_le μ F hC h
  have hlt : spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      < ENNReal.ofReal (C + ε) :=
    lt_of_le_of_lt hsr ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (lt_add_of_pos_right C hε))
  have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius
    (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
  have hev := hg.eventually_lt_const hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (‖WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1)‖₊ : ℝ≥0∞)
      ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ ENNReal.ofReal (C + ε) :=
    (hN (n + 1) (le_trans hn (Nat.le_succ n))).le
  rw [← toLp_inr_npow μ F n, WithLp.unitization_nnnorm_inr] at h1
  have hexp : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.coe_rpow_of_nonneg _ hexp,
    show ENNReal.ofReal (C + ε) = (((C + ε).toNNReal : ℝ≥0) : ℝ≥0∞) from rfl,
    ENNReal.coe_le_coe] at h1
  have h2 := NNReal.coe_le_coe.mpr h1
  rw [NNReal.coe_rpow, coe_nnnorm, Real.coe_toNNReal _ (by positivity)] at h2
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h2
  exact h2

end L1G

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# The Stone–Weierstrass theorem for functions vanishing at infinity

This file fills a gap in Mathlib (general-purpose material with no project-specific content)
and is a candidate for upstreaming; see `UPSTREAMING.md` for the audit and target locations.

Let `X` be a locally compact Hausdorff space and `𝕜` be either `ℝ` or `ℂ`.  This file proves the
non-unital version of the Stone–Weierstrass theorem: a non-unital star subalgebra `A` of
`C₀(X, 𝕜)`, the continuous functions on `X` vanishing at infinity, is dense provided that it
separates the points of `X` and vanishes nowhere (that is, for every `x : X` there is some
`f ∈ A` with `f x ≠ 0`).

The proof passes through the one-point compactification `OnePoint X`.  Functions vanishing at
infinity extend by `0` to continuous functions on `OnePoint X`, isometrically identifying
`C₀(X, 𝕜)` with the (closed) kernel of the evaluation map at the point `∞`.  The unital star
subalgebra of `C(OnePoint X, 𝕜)` generated by the image of `A` separates the points of
`OnePoint X` (the nowhere-vanishing hypothesis separates points of `X` from `∞`), hence is dense
by the compact Stone–Weierstrass theorem, and intersecting with the kernel of evaluation at `∞`
recovers the density of `A`.

## Main definitions

* `ZeroAtInftyContinuousMap.toContinuousMapOnePoint`: the extension of `f : C₀(X, β)` to a
  continuous map on `OnePoint X` taking the value `0` at `∞`.
* `ZeroAtInftyContinuousMap.toContinuousMapOnePointHom`: the extension map bundled as a
  non-unital star algebra homomorphism `C₀(X, 𝕜) →⋆ₙₐ[𝕜] C(OnePoint X, 𝕜)`.

## Main statements

* `ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_dense_of_separatesPoints`: a non-unital star
  subalgebra of `C₀(X, 𝕜)` which separates points and vanishes nowhere is dense.
* `ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_topologicalClosure_eq_top_of_separatesPoints`:
  the same statement, phrased as `A.topologicalClosure = ⊤`.
-/


open Filter Topology OnePoint

open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section OnePointExtension

variable {X : Type*} [TopologicalSpace X] [R1Space X]

section Zero

variable {β : Type*} [TopologicalSpace β] [Zero β]

/-- The extension of `f : C₀(X, β)` to the one-point compactification of `X`, taking the value
`0` at the point `∞`. -/
def toContinuousMapOnePoint (f : C₀(X, β)) : C(OnePoint X, β) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    rw [coclosedCompact_eq_cocompact]
    exact zero_at_infty f

@[simp]
theorem toContinuousMapOnePoint_apply_coe (f : C₀(X, β)) (x : X) :
    toContinuousMapOnePoint f (x : OnePoint X) = f x :=
  rfl

@[simp]
theorem toContinuousMapOnePoint_apply_infty (f : C₀(X, β)) :
    toContinuousMapOnePoint f ∞ = 0 :=
  rfl

end Zero

/-- Extension to the one-point compactification is an isometry, since the extension takes the
value `0` at `∞`. -/
theorem isometry_toContinuousMapOnePoint {β : Type*} [PseudoMetricSpace β] [Zero β] :
    Isometry (toContinuousMapOnePoint : C₀(X, β) → C(OnePoint X, β)) := by
  refine Isometry.of_dist_eq fun f g =>
    le_antisymm ((ContinuousMap.dist_le dist_nonneg).mpr fun p => ?_) ?_
  · induction p using OnePoint.rec with
    | infty => simp
    | coe x =>
      calc dist (toContinuousMapOnePoint f x) (toContinuousMapOnePoint g x)
          = dist (f.toBCF x) (g.toBCF x) := rfl
        _ ≤ dist f.toBCF g.toBCF := BoundedContinuousFunction.dist_coe_le_dist x
        _ = dist f g := dist_toBCF_eq_dist
  · rw [← dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
    calc dist (f.toBCF x) (g.toBCF x)
        = dist (toContinuousMapOnePoint f (x : OnePoint X))
            (toContinuousMapOnePoint g (x : OnePoint X)) := rfl
      _ ≤ dist (toContinuousMapOnePoint f) (toContinuousMapOnePoint g) :=
          ContinuousMap.dist_apply_le_dist _

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Extension to the one-point compactification, as a non-unital star algebra homomorphism from
`C₀(X, 𝕜)` to `C(OnePoint X, 𝕜)`. -/
def toContinuousMapOnePointHom : C₀(X, 𝕜) →⋆ₙₐ[𝕜] C(OnePoint X, 𝕜) where
  toFun := toContinuousMapOnePoint
  map_smul' r f := by ext p; induction p using OnePoint.rec <;> simp
  map_zero' := by ext p; induction p using OnePoint.rec <;> simp
  map_add' f g := by ext p; induction p using OnePoint.rec <;> simp
  map_mul' f g := by ext p; induction p using OnePoint.rec <;> simp
  map_star' f := by ext p; induction p using OnePoint.rec <;> simp

@[simp]
theorem coe_toContinuousMapOnePointHom :
    ⇑(toContinuousMapOnePointHom 𝕜 : C₀(X, 𝕜) →⋆ₙₐ[𝕜] C(OnePoint X, 𝕜)) =
      toContinuousMapOnePoint :=
  rfl

end OnePointExtension

section StoneWeierstrass

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Stone–Weierstrass theorem for functions vanishing at infinity**: a non-unital star
subalgebra `A` of `C₀(X, 𝕜)`, where `X` is a locally compact Hausdorff space and `𝕜` is either
`ℝ` or `ℂ`, is dense if it separates points and vanishes nowhere. -/
theorem nonUnitalStarSubalgebra_dense_of_separatesPoints
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hnz : ∀ x : X, ∃ f ∈ A, f x ≠ 0) :
    Dense (A : Set C₀(X, 𝕜)) := by
  -- `M` is the image of `A` in `C(OnePoint X, 𝕜)` under extension by `0` at `∞`, and `B` is the
  -- unital star subalgebra it generates; `φ` is evaluation at `∞`.
  set M : NonUnitalStarSubalgebra 𝕜 C(OnePoint X, 𝕜) := A.map (toContinuousMapOnePointHom 𝕜)
    with hM
  set B : StarSubalgebra 𝕜 C(OnePoint X, 𝕜) := StarAlgebra.adjoin 𝕜 (M : Set C(OnePoint X, 𝕜))
    with hB
  set φ : C(OnePoint X, 𝕜) →⋆ₐ[𝕜] 𝕜 := ContinuousMap.evalStarAlgHom 𝕜 𝕜 (∞ : OnePoint X)
    with hφ
  -- Every element of `M` vanishes at `∞`.
  have hM0 : ∀ g ∈ M, g ∞ = 0 := by
    intro g hg
    obtain ⟨f, -, rfl⟩ := NonUnitalStarSubalgebra.mem_map.mp hg
    simp
  have hMB : (M : Set C(OnePoint X, 𝕜)) ⊆ B := StarAlgebra.subset_adjoin 𝕜 _
  have hΦA : ∀ f ∈ A, toContinuousMapOnePoint f ∈ M := fun f hf =>
    NonUnitalStarSubalgebra.mem_map.mpr ⟨f, hf, rfl⟩
  -- `B` separates the points of `OnePoint X`: points of `X` are separated by `A`, and the
  -- nowhere-vanishing hypothesis separates points of `X` from `∞`.
  have hBsep : B.SeparatesPoints := by
    intro p q hpq
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hpq
      | coe y =>
        obtain ⟨f, hfA, hfy⟩ := hnz y
        exact ⟨_, ⟨_, hMB (hΦA f hfA), rfl⟩, by simpa using Ne.symm hfy⟩
    | coe x =>
      induction q using OnePoint.rec with
      | infty =>
        obtain ⟨f, hfA, hfx⟩ := hnz x
        exact ⟨_, ⟨_, hMB (hΦA f hfA), rfl⟩, by simpa using hfx⟩
      | coe y =>
        obtain ⟨f, hfA, hfxy⟩ := hsep x y (by simpa using hpq)
        exact ⟨_, ⟨_, hMB (hΦA f hfA), rfl⟩, by simpa using hfxy⟩
  -- Hence `B` is dense, by the compact Stone-Weierstrass theorem.
  have hBdense : closure (B : Set C(OnePoint X, 𝕜)) = Set.univ := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hBsep,
      StarSubalgebra.coe_top]
  -- Intersecting `B` with the kernel of the evaluation at `∞` recovers `M`, since an element
  -- of `B` is the sum of an element of `M` and a constant.
  have hBM : (B : Set C(OnePoint X, 𝕜)) ∩ RingHom.ker φ = (M : Set C(OnePoint X, 𝕜)) := by
    ext g
    constructor
    · rintro ⟨hgB, hgφ⟩
      rw [SetLike.mem_coe, ← StarSubalgebra.mem_toSubalgebra, ← Subalgebra.mem_toSubmodule,
        hB, StarAlgebra.adjoin_nonUnitalStarSubalgebra_eq_span, Submodule.mem_sup] at hgB
      obtain ⟨u, hu, m, hm, rfl⟩ := hgB
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ] at hgφ
      rw [NonUnitalSubalgebra.mem_toSubmodule] at hm
      have hc : c = 0 := by simpa [hM0 m hm] using hgφ
      simpa [hc] using hm
    · intro hg
      refine ⟨hMB hg, ?_⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ]
      simpa using hM0 g hg
  -- Therefore the closure of `M` is exactly the kernel of the evaluation at `∞`.
  have hMker : closure (M : Set C(OnePoint X, 𝕜)) = (RingHom.ker φ : Set C(OnePoint X, 𝕜)) := by
    rw [← hBM, ContinuousMap.AlgHom.closure_ker_inter φ (continuous_eval_const _) B,
      hBdense, Set.univ_inter]
  -- Finally, pull everything back along the isometric embedding `C₀(X, 𝕜) → C(OnePoint X, 𝕜)`.
  have hemb : IsEmbedding (toContinuousMapOnePoint : C₀(X, 𝕜) → C(OnePoint X, 𝕜)) :=
    isometry_toContinuousMapOnePoint.isEmbedding
  rw [dense_iff_closure_eq, hemb.closure_eq_preimage_closure_image]
  have himage : toContinuousMapOnePoint '' (A : Set C₀(X, 𝕜)) = (M : Set C(OnePoint X, 𝕜)) := by
    rw [hM, NonUnitalStarSubalgebra.coe_map, coe_toContinuousMapOnePointHom]
  rw [himage, hMker]
  exact Set.eq_univ_of_forall fun f => by
    simp [RingHom.mem_ker, hφ]

/-- **Stone–Weierstrass theorem for functions vanishing at infinity**: a non-unital star
subalgebra `A` of `C₀(X, 𝕜)`, where `X` is a locally compact Hausdorff space and `𝕜` is either
`ℝ` or `ℂ`, has full topological closure if it separates points and vanishes nowhere. -/
theorem nonUnitalStarSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hnz : ∀ x : X, ∃ f ∈ A, f x ≠ 0) :
    A.topologicalClosure = ⊤ :=
  SetLike.ext' <|
    (nonUnitalStarSubalgebra_dense_of_separatesPoints A hsep hnz).closure_eq

end StoneWeierstrass

end ZeroAtInftyContinuousMap

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Fubini for kernels compactly supported in one variable, against a finite measure

This file fills a gap in Mathlib (general-purpose material with no project-specific content)
and is a candidate for upstreaming; see `UPSTREAMING.md` for the audit and target locations.

Mathlib's `integral_integral_swap_of_hasCompactSupport` swaps iterated integrals of jointly
continuous kernels that are compactly supported *in both variables*. This file extends the
swap to bounded jointly
continuous kernels `F : X → Y → E` that are compactly supported in only **one** variable (the
`y`-variable, say), integrated in the other variable against a **finite inner regular**
measure `σ`:

`∫ x, ∫ y, F x y ∂ν ∂σ = ∫ y, ∫ x, F x y ∂σ ∂ν`.

This is the form of Fubini needed for the symmetric-measure identity of Pontryagin duality:
there the kernel `(x, χ) ↦ f(x) χ(x) g(χ)` on `G × Ĝ` is compactly supported in `x` only,
but the character-space integration happens against finite (regular) measures.

As before there are **no product-measure or product-σ-algebra hypotheses**: the proof
truncates the kernel by Urysohn cutoffs `φ n` equal to `1` on an increasing sequence of
compact sets that exhausts `σ` (inner regularity), applies the compactly supported swap
to each truncation `φ n x • F x y`, and passes to the limit on both
sides by dominated convergence.

## Main statements

* `integral_integral_swap_of_finite_of_compactSupport`: the iterated-integral swap for a
  bounded continuous kernel vanishing for `y` outside a compact set, with `σ` a finite
  measure on `X` that is inner regular on finite-measure sets.
* `continuous_integral_right_of_forall_compl_eq_zero`,
  `continuous_integral_left_of_forall_compl_eq_zero`: the partial integral of a jointly
  continuous kernel compactly supported in the *integrated* variable only is continuous
  in the remaining variable.

## Implementation notes

The inner-regularity hypothesis is stated as `σ.InnerRegularCompactLTTop` (inner regularity
on measurable sets of finite measure with respect to compact sets), which is weaker than
`σ.InnerRegular`; the instance `[σ.InnerRegular] → σ.InnerRegularCompactLTTop` makes the
theorem directly applicable to inner regular measures. The hypotheses `[T2Space X]`,
`[LocallyCompactSpace X]` provide the Urysohn cutoffs (`RegularSpace X` is automatic there),
and `[R1Space Y]` ensures `closure K` is compact, so that the truncated kernels are honestly
compactly supported on `X × Y`. All hypotheses hold in the intended applications, where `X`
and `Y` are locally compact Hausdorff groups and `σ` is a finite Radon-type measure.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ σ : Measure X} {ν : Measure Y} {F : X → Y → E}

/-! ### Continuity of partial integrals -/

/-- If a jointly continuous kernel `F : X → Y → E` vanishes for `y` outside a fixed compact
set, then the partial integral `fun x ↦ ∫ y, F x y ∂ν` is continuous. Compared with
`continuous_integral_right`, compact support is required only in the integrated variable. -/
theorem continuous_integral_right_of_forall_compl_eq_zero
    [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) {K : Set Y} (hK : IsCompact K)
    (hsupp : ∀ x y, y ∉ K → F x y = 0) :
    Continuous fun x ↦ ∫ y, F x y ∂ν := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support hK hF.continuousOn
    fun x y _ hy ↦ hsupp x y hy

/-- If a jointly continuous kernel `F : X → Y → E` vanishes for `x` outside a fixed compact
set, then the partial integral `fun y ↦ ∫ x, F x y ∂μ` is continuous. Compared with
`continuous_integral_left`, compact support is required only in the integrated variable. -/
theorem continuous_integral_left_of_forall_compl_eq_zero
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    (hF : Continuous (uncurry F)) {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ x y, x ∉ K → F x y = 0) :
    Continuous fun y ↦ ∫ x, F x y ∂μ := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (f := fun y x ↦ F x y) hK
    (hF.comp continuous_swap).continuousOn fun y x _ hx ↦ hsupp x y hx

/-! ### The iterated-integral swap -/

/-- **Fubini for bounded continuous kernels compactly supported in one variable, against a
finite inner regular measure.** Let `F : X → Y → E` be a bounded jointly continuous kernel
vanishing for `y` outside a compact set `K`. If `σ` is a finite measure on `X` that is inner
regular (for finite-measure sets, with respect to compact sets) and `ν` is finite on compact
sets, then the iterated integrals agree:

`∫ x, ∫ y, F x y ∂ν ∂σ = ∫ y, ∫ x, F x y ∂σ ∂ν`.

There are **no** product-measure, product-σ-algebra, s-finiteness or second-countability
hypotheses; compact support in the `x`-variable is replaced by finiteness and inner
regularity of `σ`. -/
theorem integral_integral_swap_of_finite_of_compactSupport
    [T2Space X] [LocallyCompactSpace X] [R1Space Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C)
    {K : Set Y} (hK : IsCompact K) (hsupp : ∀ x y, y ∉ K → F x y = 0) :
    ∫ x, ∫ y, F x y ∂ν ∂σ = ∫ y, ∫ x, F x y ∂σ ∂ν := by
  -- Step 1: an increasing sequence of compact sets `Ks n` with `σ (Ks n)ᶜ ≤ (n : ℝ≥0∞)⁻¹`.
  have hcpt : ∀ n : ℕ, ∃ L, L ⊆ univ ∧ IsCompact L ∧ σ univ < σ L + (n : ℝ≥0∞)⁻¹ := fun n ↦
    MeasurableSet.univ.exists_isCompact_lt_add (measure_ne_top σ _)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  choose L hLsub hLcomp hLlt using hcpt
  set Ks : ℕ → Set X := fun n ↦ ⋃ m ∈ Finset.range (n + 1), L m with hKs
  have hKscomp : ∀ n, IsCompact (Ks n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun m _ ↦ hLcomp m
  have hKsmono : Monotone Ks := fun a b hab x hx ↦ by
    simp only [hKs, mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
    obtain ⟨m, hm, hxm⟩ := hx
    exact ⟨m, by omega, hxm⟩
  have hKscompl : ∀ n, σ (Ks n)ᶜ ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hLK : L n ⊆ Ks n := fun x hx ↦ by
      simp only [hKs, mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨n, by omega, hx⟩
    refine (measure_mono (compl_subset_compl.2 hLK)).trans ?_
    rw [measure_compl (hLcomp n).isClosed.measurableSet (measure_ne_top σ _)]
    exact tsub_le_iff_left.2 (hLlt n).le
  -- Step 2: Urysohn cutoffs `φ n` equal to `1` on `Ks n`.
  choose φ hφ1 hφ0 hφsupp hφ01 using fun n ↦
    exists_continuous_one_zero_of_isCompact (hKscomp n) isClosed_empty (disjoint_empty _)
  have hφnorm : ∀ n x, ‖φ n x‖ ≤ 1 := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 n x).1]
    exact (hφ01 n x).2
  -- σ-almost every point eventually lies in `Ks n`, so the cutoffs converge to `1`.
  have hae : ∀ᵐ x ∂σ, ∀ᶠ n in atTop, φ n x = 1 := by
    have h0 : σ (⋃ n, Ks n)ᶜ = 0 := by
      rw [compl_iUnion]
      by_contra h
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
      exact absurd ((measure_mono (iInter_subset _ n)).trans (hKscompl n)) (not_le.2 hn)
    have hmem : ∀ᵐ x ∂σ, x ∈ ⋃ n, Ks n := by
      rw [ae_iff]
      exact h0
    filter_upwards [hmem] with x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact eventually_atTop.2 ⟨n, fun m hm ↦ hφ1 m (hKsmono hm hn)⟩
  -- Step 3: the truncated kernels `φ n x • F x y` are continuous and compactly supported,
  -- so Mathlib's compactly supported swap applies to them.
  have hFncont : ∀ n, Continuous (uncurry fun x y ↦ φ n x • F x y) := fun n ↦
    ((φ n).continuous.comp continuous_fst).smul hF
  have hFnsupp : ∀ n, HasCompactSupport (uncurry fun x y ↦ φ n x • F x y) := by
    intro n
    apply HasCompactSupport.intro' ((hφsupp n).isCompact.prod hK.closure)
      ((isClosed_tsupport _).prod isClosed_closure)
    rintro ⟨x, y⟩ hxy
    rw [uncurry_apply_pair]
    by_cases hx : x ∈ tsupport (φ n)
    · have hy : y ∉ K := fun hyK ↦ hxy (mk_mem_prod hx (subset_closure hyK))
      rw [hsupp x y hy, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hswap : ∀ n : ℕ, ∫ x, ∫ y, φ n x • F x y ∂ν ∂σ = ∫ y, ∫ x, φ n x • F x y ∂σ ∂ν :=
    fun n ↦ integral_integral_swap_of_hasCompactSupport (hFncont n) (hFnsupp n)
  -- The partial integral in `y` is continuous and uniformly bounded.
  have hg : Continuous fun x ↦ ∫ y, F x y ∂ν :=
    continuous_integral_right_of_forall_compl_eq_zero hF hK hsupp
  have hg_bound : ∀ x, ‖∫ y, F x y ∂ν‖ ≤ C * ν.real K := fun x ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hsupp x y hy]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y _ ↦ hC x y
  -- Step 4a: convergence of the left-hand sides, by dominated convergence over `σ`.
  have hLHS : Tendsto (fun n ↦ ∫ x, ∫ y, φ n x • F x y ∂ν ∂σ) atTop
      (𝓝 (∫ x, ∫ y, F x y ∂ν ∂σ)) := by
    have hmain : Tendsto (fun n ↦ ∫ x, φ n x • ∫ y, F x y ∂ν ∂σ) atTop
        (𝓝 (∫ x, ∫ y, F x y ∂ν ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * ν.real K)
        (fun n ↦ (((φ n).continuous.smul hg).integrable_of_hasCompactSupport
          (hφsupp n).smul_right).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hg_bound x)
      · filter_upwards [hae] with x hx
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hx] with n hn
        rw [hn, one_smul]
    refine hmain.congr fun n ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (integral_smul (φ n x) (F x)).symm
  -- Step 4b: convergence of the right-hand sides, by dominated convergence over `ν`
  -- (outer) and over `σ` (inner).
  have hGncont : ∀ n, Continuous fun y ↦ ∫ x, φ n x • F x y ∂σ := fun n ↦
    continuous_integral_left_of_forall_compl_eq_zero (hFncont n) (hφsupp n).isCompact
      fun x y hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hGnsupp : ∀ n, HasCompactSupport fun y ↦ ∫ x, φ n x • F x y ∂σ := fun n ↦
    HasCompactSupport.intro' hK.closure isClosed_closure fun y hy ↦ by
      have h : ∀ x, φ n x • F x y = 0 := fun x ↦ by
        rw [hsupp x y fun hyK ↦ hy (subset_closure hyK), smul_zero]
      simp [h]
  have hRHS : Tendsto (fun n ↦ ∫ y, ∫ x, φ n x • F x y ∂σ ∂ν) atTop
      (𝓝 (∫ y, ∫ x, F x y ∂σ ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      ((closure K).indicator fun _ ↦ C * σ.real univ)
      (fun n ↦ ((hGncont n).integrable_of_hasCompactSupport
        (hGnsupp n)).aestronglyMeasurable) ?_
      (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · rw [integrable_indicator_iff isClosed_closure.measurableSet]
      exact integrableOn_const hK.closure.measure_ne_top
    · by_cases hy : y ∈ closure K
      · rw [indicator_of_mem hy]
        refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ ?_)
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hC x y)
      · have hy' : ∀ x, φ n x • F x y = 0 := fun x ↦ by
          rw [hsupp x y fun h ↦ hy (subset_closure h), smul_zero]
        simp [hy', indicator_of_notMem hy]
    · -- inner convergence, for every `y`, by dominated convergence over `σ`
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ (((φ n).continuous.smul (hF.uncurry_right y)).integrable_of_hasCompactSupport
          (hφsupp n).smul_right).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hC x y)
      · filter_upwards [hae] with x hx
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hx] with n hn
        rw [hn, one_smul]
  -- Step 5: identify the limits.
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hswap n).symm)

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Density of Fourier transforms in `C₀(Ĝ)` and Fourier–Stieltjes uniqueness

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
proves that the Fourier transforms of continuous compactly supported functions are dense in
`C₀(Ĝ, ℂ)`, the continuous functions vanishing at infinity on the Pontryagin dual, and
deduces the uniqueness theorem for Fourier–Stieltjes transforms of finite positive regular
measures on the dual group.

## Main definitions

* `ccFourierC0 μ f hfc hfs`: the Fourier transform of a continuous compactly supported
  `f : G → ℂ`, bundled as an element of `C₀(Ĝ, ℂ)` (continuity plus Riemann–Lebesgue);
* `ccFourierSubalgebra μ`: the set of all such transforms, as a non-unital star subalgebra
  of `C₀(Ĝ, ℂ)` (closed under multiplication by `fourierTransform_mconv`, under star by
  `fourierTransform_mstar`, and under the linear operations).

## Main results

* `dense_ccFourierSubalgebra`: **density of `C_c` transforms in `C₀(Ĝ, ℂ)`**, by the
  Stone–Weierstrass theorem for functions vanishing at infinity together with the
  separation (`fourierTransform_separates`) and non-vanishing
  (`exists_fourierTransform_eq_one`) properties of the transform;
* `exists_cc_fourier_close`: the approximation form — every `u ∈ C₀(Ĝ, ℂ)` is within `ε`
  of the transform of some `C_c` function;
* `Continuous.eq_zero_of_forall_integral_cc_eq_zero`: a bounded-continuous-testing lemma on
  a locally compact Hausdorff space carrying an open-positive measure — a continuous
  function integrating to zero against every nonnegative real `C_c` test function vanishes
  identically;
* `measure_ext_of_forall_integral_char_eq`: **uniqueness of Fourier–Stieltjes transforms**:
  two finite positive regular measures on `Ĝ` whose character integrals
  `∫ χ, χ x ∂σ` agree for every `x : G` are equal.  The proof combines the Fubini theorem
  of `Pontryagin.Mathlib.FiniteMeasureFubini` (to convert integrals of transforms into transforms
  of the hypothesis), the density theorem, and Mathlib's
  `Measure.ext_of_integral_eq_on_compactlySupported`.
-/


open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal ZeroAtInfty CompactlySupported

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used to beta-reduce goals and to cross the definitional equality between the
-- bundled `C₀` transform and `fourierTransform`.

namespace PontryaginDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-! ### The `C₀` bundling of `C_c` transforms -/

section CcFourierC0

/-- The Fourier transform of a continuous compactly supported function, bundled as an
element of `C₀(Ĝ, ℂ)`: it is continuous by `continuous_fourierTransform` and vanishes at
infinity by the Riemann–Lebesgue lemma `tendsto_fourierTransform_cocompact`. -/
def ccFourierC0 (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    C₀(PontryaginDual G, ℂ) where
  toFun := fourierTransform μ f
  continuous_toFun := continuous_fourierTransform μ (hfc.integrable_of_hasCompactSupport hfs)
  zero_at_infty' :=
    tendsto_fourierTransform_cocompact μ (hfc.integrable_of_hasCompactSupport hfs)

@[simp]
theorem coe_ccFourierC0 (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ⇑(ccFourierC0 μ f hfc hfs) = fourierTransform μ f :=
  rfl

theorem ccFourierC0_apply (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (χ : PontryaginDual G) : ccFourierC0 μ f hfc hfs χ = fourierTransform μ f χ :=
  rfl

end CcFourierC0

/-! ### The subalgebra of `C_c` transforms and its density -/

section Subalgebra

/-- The set of Fourier transforms of continuous compactly supported functions, as a
non-unital star subalgebra of `C₀(Ĝ, ℂ)`.  Multiplicativity is `fourierTransform_mconv`
(the convolution of two `C_c` functions is again `C_c`), the star operation is
`fourierTransform_mstar`, and the linear structure comes from linearity of the
transform. -/
def ccFourierSubalgebra : NonUnitalStarSubalgebra ℂ C₀(PontryaginDual G, ℂ) where
  carrier := {u | ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
    u = ccFourierC0 μ f hfc hfs}
  add_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    refine ⟨f + g, hfc.add hgc, hfs.add hgs, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.add_apply]
    exact (congrFun (fourierTransform_add μ (hfc.integrable_of_hasCompactSupport hfs)
      (hgc.integrable_of_hasCompactSupport hgs)) χ).symm
  zero_mem' := by
    refine ⟨0, continuous_const, HasCompactSupport.zero, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.zero_apply]
    show (0 : ℂ) = fourierTransform μ (0 : G → ℂ) χ
    rw [fourierTransform_apply]
    simp
  mul_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    refine ⟨mconv μ f g, hfc.mconv μ hfs hgc hgs, hfs.mconv μ hgs, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.mul_apply]
    exact (fourierTransform_mconv μ hfc hfs hgc hgs χ).symm
  smul_mem' := by
    rintro c u ⟨f, hfc, hfs, rfl⟩
    refine ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f), ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.smul_apply]
    exact (congrFun (fourierTransform_smul μ c f) χ).symm
  star_mem' := by
    rintro u ⟨f, hfc, hfs, rfl⟩
    refine ⟨mstar f, hfc.mstar, hfs.mstar, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    exact (fourierTransform_mstar μ f χ).symm

theorem mem_ccFourierSubalgebra_iff {u : C₀(PontryaginDual G, ℂ)} :
    u ∈ ccFourierSubalgebra μ ↔
      ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
        u = ccFourierC0 μ f hfc hfs :=
  Iff.rfl

theorem ccFourierC0_mem_ccFourierSubalgebra (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) : ccFourierC0 μ f hfc hfs ∈ ccFourierSubalgebra μ :=
  ⟨f, hfc, hfs, rfl⟩

/-- **Density of `C_c` Fourier transforms in `C₀(Ĝ, ℂ)`**, by the Stone–Weierstrass theorem
for functions vanishing at infinity: the subalgebra of transforms separates characters
(`fourierTransform_separates`) and vanishes nowhere (`exists_fourierTransform_eq_one`). -/
theorem dense_ccFourierSubalgebra :
    Dense (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
  refine ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_dense_of_separatesPoints
    (ccFourierSubalgebra μ) (fun χ χ' hne => ?_) (fun χ => ?_)
  · obtain ⟨f, hfc, hfs, hsep⟩ := fourierTransform_separates μ hne
    exact ⟨ccFourierC0 μ f hfc hfs,
      ccFourierC0_mem_ccFourierSubalgebra μ f hfc hfs, hsep⟩
  · obtain ⟨f, hfc, hfs, hone⟩ := exists_fourierTransform_eq_one μ χ
    refine ⟨ccFourierC0 μ f hfc hfs,
      ccFourierC0_mem_ccFourierSubalgebra μ f hfc hfs, ?_⟩
    show fourierTransform μ f χ ≠ 0
    rw [hone]
    exact one_ne_zero

/-- Approximation form of the density theorem: every function in `C₀(Ĝ, ℂ)` is within `ε`
of the Fourier transform of a continuous compactly supported function. -/
theorem exists_cc_fourier_close (u : C₀(PontryaginDual G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
      ‖ccFourierC0 μ f hfc hfs - u‖ ≤ ε := by
  obtain ⟨v, hvA, hvu⟩ := Metric.mem_closure_iff.mp (dense_ccFourierSubalgebra μ u) ε hε
  obtain ⟨f, hfc, hfs, rfl⟩ := hvA
  refine ⟨f, hfc, hfs, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hvu.le

end Subalgebra

/-! ### Integration of `C₀` functions against finite measures -/

section C0Integration

variable {Y : Type*} [TopologicalSpace Y]

theorem _root_.ZeroAtInftyContinuousMap.norm_apply_le (v : C₀(Y, ℂ)) (p : Y) : ‖v p‖ ≤ ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm v.toBCF p

variable {mY : MeasurableSpace Y} [OpensMeasurableSpace Y]
  (σ : Measure Y) [IsFiniteMeasure σ]

/-- A continuous function vanishing at infinity is integrable against every finite Borel
measure. -/
theorem _root_.ZeroAtInftyContinuousMap.integrable (v : C₀(Y, ℂ)) : Integrable (⇑v) σ :=
  (integrable_const ‖v‖).mono' (map_continuous v).aestronglyMeasurable
    (Eventually.of_forall fun p => v.norm_apply_le p)

/-- Integration against a finite measure is a continuous functional on `C₀`. -/
theorem _root_.MeasureTheory.continuous_integral_zeroAtInfty :
    Continuous fun v : C₀(Y, ℂ) => ∫ p, v p ∂σ := by
  refine (LipschitzWith.of_dist_le_mul (K := (σ Set.univ).toNNReal) fun v w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖(∫ p, v p ∂σ) - ∫ p, w p ∂σ‖
      = ‖∫ p, (v p - w p) ∂σ‖ := by
        rw [integral_sub (v.integrable σ) (w.integrable σ)]
    _ ≤ ∫ _, ‖v - w‖ ∂σ := by
        refine norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun p => ?_)
        rw [← ZeroAtInftyContinuousMap.sub_apply]
        exact (v - w).norm_apply_le p
    _ = σ.real Set.univ * ‖v - w‖ := by rw [integral_const, smul_eq_mul]
    _ = ((σ Set.univ).toNNReal : ℝ) * ‖v - w‖ := rfl

end C0Integration

/-! ### Testing a bounded continuous function against nonnegative `C_c` functions -/

section Testing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Testing lemma**: on a locally compact Hausdorff space carrying an open-positive
measure that is finite on compacts, a continuous function whose integral against every
nonnegative continuous compactly supported real test function vanishes is identically
zero.  (No global bound on `u` is needed: the test functions have compact support.) -/
theorem _root_.Continuous.eq_zero_of_forall_integral_cc_eq_zero {u : X → ℂ} (hu : Continuous u)
    (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ x, f x • u x ∂ν = 0) :
    ∀ x, u x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < ‖u x₀‖ := norm_pos_iff.mpr hne
  -- a neighborhood of `x₀` where `u` is within `‖u x₀‖ / 2` of `u x₀`
  have hVnhds : {x : X | ‖u x - u x₀‖ < ‖u x₀‖ / 2} ∈ nhds x₀ := by
    have hc : Continuous fun x => ‖u x - u x₀‖ := (hu.sub continuous_const).norm
    have h0 : Set.Iio (‖u x₀‖ / 2) ∈ nhds ((fun x => ‖u x - u x₀‖) x₀) := by
      simpa using Iio_mem_nhds (half_pos hpos)
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨V, hVsub, hVopen, hVx₀⟩ := mem_nhds_iff.mp hVnhds
  -- a compact set between `x₀` and `V`, and a Urysohn bump supported inside it
  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hVx₀)
  obtain ⟨g, hg1, hg0, hgs, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have hgnonneg : ∀ x, 0 ≤ g x := fun x => (hg01 x).1
  have hgsupp : tsupport ⇑g ⊆ {x : X | ‖u x - u x₀‖ < ‖u x₀‖ / 2} := by
    have h1 : support ⇑g ⊆ interior L := fun x hx => by
      by_contra hxL
      exact hx (hg0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVsub)
  have hgint : Integrable (⇑g) ν := g.continuous.integrable_of_hasCompactSupport hgs
  have hgpos : 0 < ∫ x, g x ∂ν :=
    integral_pos_of_integrable_nonneg_nonzero (x := x₀) g.continuous hgint
      (fun x => (hg01 x).1) (by rw [hg1 rfl]; exact one_ne_zero)
  -- the tested integral splits as `∫ g • (u - u x₀) + (∫ g) • u x₀`
  have hint1 : Integrable (fun x => g x • (u x - u x₀)) ν :=
    (g.continuous.smul (hu.sub continuous_const)).integrable_of_hasCompactSupport
      hgs.smul_right
  have hint2 : Integrable (fun x => g x • u x₀) ν := hgint.smul_const (u x₀)
  have hsplit : ∫ x, g x • u x ∂ν
      = (∫ x, g x • (u x - u x₀) ∂ν) + (∫ x, g x ∂ν) • u x₀ := by
    rw [← integral_smul_const, ← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show g x • u x = g x • (u x - u x₀) + g x • u x₀
    rw [smul_sub, sub_add_cancel]
  have hzero : ∫ x, g x • u x ∂ν = 0 := h ⇑g g.continuous hgs hgnonneg
  have hsum : (∫ x, g x • (u x - u x₀) ∂ν) + (∫ x, g x ∂ν) • u x₀ = 0 := by
    rw [← hsplit]
    exact hzero
  have hneg : (∫ x, g x ∂ν) • u x₀ = -(∫ x, g x • (u x - u x₀) ∂ν) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hsum)
  -- the error term is at most `(∫ g) · ‖u x₀‖ / 2`
  have hbound : ‖∫ x, g x • (u x - u x₀) ∂ν‖ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) := by
    have hpt : ∀ x, ‖g x • (u x - u x₀)‖ ≤ g x * (‖u x₀‖ / 2) := by
      intro x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgnonneg x)]
      by_cases hx : x ∈ tsupport ⇑g
      · exact mul_le_mul_of_nonneg_left (hgsupp hx).le (hgnonneg x)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    refine (norm_integral_le_of_norm_le (hgint.mul_const _)
      (Eventually.of_forall hpt)).trans_eq ?_
    exact integral_mul_const _ _
  -- hence `(∫ g) · ‖u x₀‖ ≤ (∫ g) · ‖u x₀‖ / 2`, a contradiction
  have hfinal : (∫ x, g x ∂ν) * ‖u x₀‖ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) :=
    calc (∫ x, g x ∂ν) * ‖u x₀‖
        = ‖(∫ x, g x ∂ν) • u x₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgpos.le]
      _ = ‖∫ x, g x • (u x - u x₀) ∂ν‖ := by rw [hneg, norm_neg]
      _ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) := hbound
  have hcontra : ‖u x₀‖ ≤ ‖u x₀‖ / 2 := le_of_mul_le_mul_left hfinal hgpos
  linarith

end Testing

/-! ### Uniqueness of Fourier–Stieltjes transforms -/

section FourierStieltjes

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

/-- Integrating a `C_c` Fourier transform against a finite (inner regular) measure on the
dual group computes the `μ`-integral of `f` against the conjugated character integral:

`∫ χ, 𝓕f(χ) ∂σ = ∫ x, f x * conj (∫ χ, χ x ∂σ) ∂μ`.

This is the Fubini step of the Fourier–Stieltjes uniqueness theorem; the iterated-integral
swap is `integral_integral_swap_of_finite_of_compactSupport`, which requires no product
σ-algebra. -/
theorem integral_fourierTransform_cc (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ]
    [σ.InnerRegularCompactLTTop] {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ χ, fourierTransform μ f χ ∂σ = ∫ x, f x * conj (∫ χ, (χ x : ℂ) ∂σ) ∂μ := by
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support hfs
  -- joint continuity of the kernel `(χ, x) ↦ f x * conj (χ x)`
  have heval : Continuous fun p : PontryaginDual G × G => ((p.1 p.2 : Circle) : ℂ) := by
    change Continuous fun p : (G →ₜ* Circle) × G => ((p.1 p.2 : Circle) : ℂ)
    exact continuous_induced_dom.comp continuous_eval
  have hFc : Continuous (uncurry fun (χ : PontryaginDual G) (x : G) =>
      f x * conj (χ x : ℂ)) :=
    (hfc.comp continuous_snd).mul (Complex.continuous_conj.comp heval)
  have hFb : ∀ (χ : PontryaginDual G) (x : G), ‖f x * conj (χ x : ℂ)‖ ≤ C := by
    intro χ x
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact hC x
  have hFsupp : ∀ (χ : PontryaginDual G) (x : G), x ∉ tsupport f →
      f x * conj (χ x : ℂ) = 0 := fun χ x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  calc ∫ χ, fourierTransform μ f χ ∂σ
      = ∫ χ, ∫ x, f x * conj (χ x : ℂ) ∂μ ∂σ := rfl
    _ = ∫ x, ∫ χ, f x * conj (χ x : ℂ) ∂σ ∂μ :=
        integral_integral_swap_of_finite_of_compactSupport hFc hFb hfs hFsupp
    _ = ∫ x, f x * conj (∫ χ, (χ x : ℂ) ∂σ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        calc ∫ χ, f x * conj (χ x : ℂ) ∂σ
            = f x * ∫ χ, conj (χ x : ℂ) ∂σ := integral_const_mul _ _
          _ = f x * conj (∫ χ, (χ x : ℂ) ∂σ) := by rw [integral_conj]

include μ in
/-- **Uniqueness of Fourier–Stieltjes transforms.**  Two finite positive regular measures
on the Pontryagin dual whose character integrals agree — `∫ χ, χ x ∂σ₁ = ∫ χ, χ x ∂σ₂` for
every `x : G` — are equal.

The proof tests the measures against the Fourier transforms of `C_c` functions (where the
hypothesis enters through `integral_fourierTransform_cc`), extends by density
(`dense_ccFourierSubalgebra`) and continuity of integration to all of `C₀(Ĝ, ℂ)`, and
concludes by Riesz–Markov uniqueness (`Measure.ext_of_integral_eq_on_compactlySupported`)
applied to real compactly supported test functions. -/
theorem measure_ext_of_forall_integral_char_eq
    {σ₁ σ₂ : Measure (PontryaginDual G)} [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [σ₁.Regular] [σ₂.Regular]
    (h : ∀ x : G, ∫ χ, (χ x : ℂ) ∂σ₁ = ∫ χ, (χ x : ℂ) ∂σ₂) : σ₁ = σ₂ := by
  -- Step 1: the two integration functionals agree on the dense subalgebra of transforms.
  have hEqOn : Set.EqOn (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₁)
      (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₂)
      (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
    intro v hv
    obtain ⟨f, hfc, hfs, rfl⟩ := hv
    show ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₁ = ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₂
    simp only [ccFourierC0_apply]
    rw [integral_fourierTransform_cc μ σ₁ hfc hfs, integral_fourierTransform_cc μ σ₂ hfc hfs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show f x * conj (∫ χ, (χ x : ℂ) ∂σ₁) = f x * conj (∫ χ, (χ x : ℂ) ∂σ₂)
    rw [h x]
  -- Step 2: by density and continuity, they agree on all of `C₀(Ĝ, ℂ)`.
  have hfun : (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₁)
      = fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₂ :=
    Continuous.ext_on (dense_ccFourierSubalgebra μ)
      (continuous_integral_zeroAtInfty σ₁) (continuous_integral_zeroAtInfty σ₂) hEqOn
  -- Step 3: test against real compactly supported functions and apply Riesz–Markov
  -- uniqueness.
  refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun γ => ?_
  have hγc : Continuous fun χ : PontryaginDual G => ((γ χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (map_continuous γ)
  have hγs : HasCompactSupport fun χ : PontryaginDual G => ((γ χ : ℝ) : ℂ) :=
    γ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have h2 : ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₁ = ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₂ :=
    congrFun hfun
      { toFun := fun χ => ((γ χ : ℝ) : ℂ)
        continuous_toFun := hγc
        zero_at_infty' := hγs.is_zero_at_infty }
  rw [show ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₁ = ((∫ χ, γ χ ∂σ₁ : ℝ) : ℂ) from integral_ofReal,
    show ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₂ = ((∫ χ, γ χ ∂σ₂ : ℝ) : ℂ) from integral_ofReal] at h2
  exact_mod_cast h2

end FourierStieltjes

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Bochner's theorem

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
proves **Bochner's theorem**: every continuous function `φ : G → ℂ` of positive type is the
Fourier–Stieltjes transform of a unique finite positive regular measure `σ` on the Pontryagin
dual,

`φ x = ∫ χ, χ x ∂σ`.

The proof follows the positive-functional/Gelfand route (no GNS construction, no spectral
theorem, no Krein–Milman):

1. `posPairing μ hφ hφc F = ∫ x, F x * φ x ∂μ` is a continuous linear functional on `L¹(G)`
   with `‖posPairing F‖ ≤ (φ 1).re * ‖F‖`, conjugate-symmetric for the star involution
   (`posPairing_L1star`) and nonnegative on star-squares
   (`posPairing_star_mul_self_nonneg`, from
   `IsPositiveType.integral_mconv_mstar_mul_nonneg` by density).
2. The sesquilinear form `B X Y = posPairing (X⋆ * Y)` satisfies the Cauchy–Schwarz
   inequality (`norm_posPairing_mul_sq_le`), by the classical discriminant argument.
3. An approximate-identity argument upgrades this to
   `‖posPairing F‖² ≤ (φ 1).re * (posPairing (F⋆ * F)).re` (`norm_posPairing_sq_le`).
4. Iterating along the powers `P^(2^n)` of `P = F⋆ * F` and invoking the Gelfand spectral
   radius formula (`L1G.exists_norm_npow_rpow_le`) yields the fundamental bound
   `‖posPairing F‖ ≤ (φ 1).re * ‖𝓕F‖_∞` (`norm_posPairing_le_fourier`).
5. Hence `posPairing` descends along the Fourier transform to a continuous linear functional
   `bochnerCLM` on `C₀(Ĝ, ℂ)` (using the density `dense_ccFourierSubalgebra`), which is
   star-compatible (`bochnerCLM_star`) and positive (`bochnerCLM_nonneg`, by a square-root
   trick).
6. Riesz–Markov–Kakutani (`RealRMK.rieszMeasure`) represents the real part of `bochnerCLM`
   by a regular measure `bochnerMeasure0`, which is finite (`bochnerMeasure0_isFiniteMeasure`)
   with total mass at most `(φ 1).re`, and `bochnerCLM u = ∫ u ∂(bochnerMeasure0)` for all
   `u ∈ C₀(Ĝ, ℂ)` (`bochnerCLM_eq_integral`).
7. Testing against continuous compactly supported functions and using the Fubini identity
   `integral_fourierTransform_cc` identifies `φ` with `x ↦ conj (∫ χ, χ x ∂bochnerMeasure0)`;
   pushing the measure forward by inversion of the dual group finishes the proof.

## Main results

* `IsPositiveType.exists_bochner_measure`: **Bochner's theorem** (existence);
* `IsPositiveType.bochner_measure_unique`: uniqueness of the representing measure;
* `IsPositiveType.bochner_measure_mass`: the total mass of the representing measure is
  `(φ 1).re`;
* `bochnerCLM` with `bochnerCLM_ccFourierC0`: the positive functional on `C₀(Ĝ, ℂ)` induced
  by `φ`, agreeing with `∫ x, f x * φ x ∂μ` on Fourier transforms of `C_c` functions;
* `norm_posPairing_le_fourier`: the fundamental spectral bound;
* `IsCompact.exists_nhds_one_forall_norm_char_sub_one_le`: equicontinuity of compact sets of
  characters;
* `ZeroAtInftyContinuousMap.exists_hasCompactSupport_norm_sub_le`: density of compactly
  supported functions in `C₀`.
-/


open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used pervasively to beta-reduce integrands and to cross the definitional equality
-- between the type synonym `L1G μ` and `Lp ℂ 1 μ`.

namespace MeasureTheory

/-! ### Density of compactly supported functions in `C₀` -/

section C0Density

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- **Compactly supported functions are dense in `C₀`**: every `u ∈ C₀(X, ℂ)` is within `ε`
of an element of `C₀(X, ℂ)` with compact support. -/
theorem _root_.ZeroAtInftyContinuousMap.exists_hasCompactSupport_norm_sub_le (u : C₀(X, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C₀(X, ℂ), HasCompactSupport ⇑w ∧ ‖w - u‖ ≤ ε := by
  -- a compact set outside which `u` is small
  have hsmall : {x : X | ‖u x‖ < ε} ∈ Filter.cocompact X := by
    have h1 : Tendsto ⇑u (Filter.cocompact X) (nhds 0) := u.zero_at_infty'
    have h2 := h1 (Metric.ball_mem_nhds (0 : ℂ) hε)
    refine Filter.mem_of_superset h2 fun x hx => ?_
    simpa [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨K₀, hK₀comp, hK₀sub⟩ := Filter.mem_cocompact.mp hsmall
  -- a Urysohn bump equal to `1` on `K₀`
  obtain ⟨ψ, hψ1, -, hψs, hψ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK₀comp isClosed_empty (Set.disjoint_empty K₀)
  have hwc : Continuous fun x => ((ψ x : ℝ) : ℂ) * u x :=
    (Complex.continuous_ofReal.comp ψ.continuous).mul (map_continuous u)
  have hws : HasCompactSupport fun x => ((ψ x : ℝ) : ℂ) * u x := by
    refine hψs.mono fun x hx => ?_
    simp only [mem_support] at hx ⊢
    intro h0
    exact hx (by rw [h0, Complex.ofReal_zero, zero_mul])
  refine ⟨⟨⟨fun x => ((ψ x : ℝ) : ℂ) * u x, hwc⟩, hws.is_zero_at_infty⟩, hws, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hε.le).mpr fun x => ?_
  show ‖((ψ x : ℝ) : ℂ) * u x - u x‖ ≤ ε
  by_cases hx : x ∈ K₀
  · have h1 : ψ x = 1 := hψ1 hx
    rw [h1, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact hε.le
  · have hxs : ‖u x‖ < ε := hK₀sub hx
    have hb : ‖((ψ x : ℝ) : ℂ) * u x - u x‖ = ‖((ψ x - 1 : ℝ) : ℂ)‖ * ‖u x‖ := by
      rw [← norm_mul]
      congr 1
      push_cast
      ring
    have h01 := hψ01 x
    have hle1 : ‖((ψ x - 1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h01.1, h01.2], by linarith [h01.1, h01.2]⟩
    calc ‖((ψ x : ℝ) : ℂ) * u x - u x‖
        = ‖((ψ x - 1 : ℝ) : ℂ)‖ * ‖u x‖ := hb
      _ ≤ 1 * ε := mul_le_mul hle1 hxs.le (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

end C0Density

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-! ### Equicontinuity of compact sets of characters -/

section Equicontinuity

/-- **Equicontinuity of a compact set of characters**: for a compact set `Q` of characters
and `ε > 0` there is a neighborhood `W` of `1` in `G` on which every `χ ∈ Q` is uniformly
within `ε` of `1`. -/
theorem _root_.IsCompact.exists_nhds_one_forall_norm_char_sub_one_le
    {Q : Set (PontryaginDual G)} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ nhds (1 : G), ∀ χ ∈ Q, ∀ x ∈ W, ‖(χ x : ℂ) - 1‖ ≤ ε := by
  obtain ⟨C, hCcomp, hCnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hrpos : 0 < min (ε / 2) Real.pi := lt_min (by linarith) Real.pi_pos
  set N : Set (PontryaginDual G) :=
    {ψ | ∀ x ∈ C, ‖(ψ x : ℂ) - 1‖ < min (ε / 2) Real.pi} with hNdef
  have hN : N ∈ nhds (1 : PontryaginDual G) :=
    PontryaginDual.eventually_uniform_arc hCcomp hrpos (min_le_right _ _)
  have hUχ : ∀ χ₀ : PontryaginDual G,
      (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N ∈ nhds χ₀ := by
    intro χ₀
    have hc : Continuous fun χ : PontryaginDual G => χ / χ₀ :=
      continuous_id.div' continuous_const
    have h1 : N ∈ nhds ((fun χ : PontryaginDual G => χ / χ₀) χ₀) := by
      simpa [div_self'] using hN
    exact hc.continuousAt.preimage_mem_nhds h1
  obtain ⟨t, -, hcover⟩ :=
    hQ.elim_nhds_subcover (fun χ₀ => (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N)
      fun χ₀ _ => hUχ χ₀
  have hVmem : ∀ χ₀ : PontryaginDual G,
      {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2} ∈ nhds (1 : G) := by
    intro χ₀
    have hc : Continuous fun x : G => ‖(χ₀ x : ℂ) - 1‖ :=
      ((continuous_induced_dom.comp (map_continuous χ₀)).sub continuous_const).norm
    have h1 : Set.Iio (ε / 2) ∈ nhds ((fun x : G => ‖(χ₀ x : ℂ) - 1‖) 1) := by
      have h2 : ((χ₀ (1 : G) : Circle) : ℂ) = 1 := by rw [_root_.map_one, Circle.coe_one]
      simpa [h2] using Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)
    exact hc.continuousAt.preimage_mem_nhds h1
  refine ⟨C ∩ ⋂ χ₀ ∈ t, {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2},
    Filter.inter_mem hCnhds ((Filter.biInter_finset_mem t).mpr fun χ₀ _ => hVmem χ₀),
    fun χ hχQ x hx => ?_⟩
  obtain ⟨hxC, hxV⟩ := hx
  obtain ⟨χ₀, hχ₀t, hχdiv⟩ : ∃ χ₀ ∈ t, χ / χ₀ ∈ N := by
    have h := hcover hχQ
    simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using h
  have h1 : ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ ≤ ε / 2 := by
    rw [PontryaginDual.norm_coe_sub_coe]
    exact ((hχdiv x hxC).trans_le (min_le_left _ _)).le
  have h2 : ‖(χ₀ x : ℂ) - 1‖ ≤ ε / 2 := (Set.mem_iInter₂.mp hxV χ₀ hχ₀t).le
  calc ‖(χ x : ℂ) - 1‖
      = ‖((χ x : ℂ) - (χ₀ x : ℂ)) + ((χ₀ x : ℂ) - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ + ‖(χ₀ x : ℂ) - 1‖ := norm_add_le _ _
    _ ≤ ε := by linarith

end Equicontinuity

/-! ### The positive pairing on `L¹(G)` -/

section PosPairing

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

/-- The integrand of the positive pairing is integrable: an `L¹` function times a bounded
continuous function. -/
private theorem integrable_coeFn_mul_posType (F : Lp ℂ 1 μ) :
    Integrable (fun x => F x * φ x) μ :=
  (L1.integrable_coeFn F).mul_bdd hφc.aestronglyMeasurable
    (Eventually.of_forall fun x => hφ.norm_apply_le x)

/-- Pairing an `L¹` class against a continuous function of positive type, as a continuous
linear functional on `L¹(G)`: `posPairing μ hφ hφc F = ∫ x, F x * φ x ∂μ`. -/
def posPairing : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun F : Lp ℂ 1 μ => ∫ x, F x * φ x ∂μ
      map_add' := fun F K => by
        rw [← integral_add (integrable_coeFn_mul_posType μ hφ hφc F)
          (integrable_coeFn_mul_posType μ hφ hφc K)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add F K] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c F => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c F] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    ⟨(φ 1).re, fun F => by
      calc ‖∫ x, F x * φ x ∂μ‖
          ≤ ∫ x, ‖F x‖ * (φ 1).re ∂μ := by
            refine norm_integral_le_of_norm_le (((L1.integrable_coeFn F).norm).mul_const _)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hφ.norm_apply_le x) (norm_nonneg _)
        _ = (φ 1).re * ‖F‖ := by
            rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]⟩

@[simp]
theorem posPairing_apply (F : Lp ℂ 1 μ) :
    posPairing μ hφ hφc F = ∫ x, F x * φ x ∂μ := rfl

/-- The fundamental norm bound `‖posPairing F‖ ≤ (φ 1).re * ‖F‖`. -/
theorem norm_posPairing_apply_le (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ‖F‖ := by
  rw [posPairing_apply]
  calc ‖∫ x, F x * φ x ∂μ‖
      ≤ ∫ x, ‖F x‖ * (φ 1).re ∂μ := by
        refine norm_integral_le_of_norm_le (((L1.integrable_coeFn F).norm).mul_const _)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ.norm_apply_le x) (norm_nonneg _)
    _ = (φ 1).re * ‖F‖ := by
        rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]

/-- On a `C_c` class, the pairing is computed by the representative. -/
theorem posPairing_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    posPairing μ hφ hφc (toLpCc μ f hfc hfs) = ∫ x, f x * φ x ∂μ := by
  rw [posPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCc μ f hfc hfs] with x hx
  rw [hx]

/-- The pairing intertwines the star involution of `L¹(G)` with complex conjugation. -/
theorem posPairing_L1star (F : Lp ℂ 1 μ) :
    posPairing μ hφ hφc (L1star μ F) = conj (posPairing μ hφ hφc F) := by
  have h1 : posPairing μ hφ hφc (L1star μ F) = ∫ x, conj (F x⁻¹) * φ x ∂μ := by
    rw [posPairing_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_L1star μ F] with x hx
    rw [hx, mstar_apply]
  rw [h1]
  calc ∫ x, conj (F x⁻¹) * φ x ∂μ
      = ∫ x, conj (F x⁻¹) * φ x⁻¹⁻¹ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show conj (F x⁻¹) * φ x = conj (F x⁻¹) * φ x⁻¹⁻¹
        rw [inv_inv]
    _ = ∫ x, conj (F x) * φ x⁻¹ ∂μ :=
        integral_inv_eq_self (fun x => conj (F x) * φ x⁻¹) μ
    _ = ∫ x, conj (F x * φ x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show conj (F x) * φ x⁻¹ = conj (F x * φ x)
        rw [hφ.apply_inv x, ← _root_.map_mul]
    _ = conj (∫ x, F x * φ x ∂μ) := integral_conj
    _ = conj (posPairing μ hφ hφc F) := by rw [posPairing_apply]

/-- **Positivity on star-squares**: `0 ≤ posPairing (F⋆ * F)`, first on `C_c` classes by
`IsPositiveType.integral_mconv_mstar_mul_nonneg`, then on all of `L¹(G)` by density. -/
theorem posPairing_star_mul_self_nonneg (F : Lp ℂ 1 μ) :
    0 ≤ posPairing μ hφ hφc (mulCLM μ (L1star μ F) F) := by
  have hcont : Continuous fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K) := by
    apply (posPairing μ hφ hφc).continuous.comp
    exact (mulCLM μ).continuous₂.comp ((continuous_L1star μ).prodMk continuous_id)
  have hclosed : IsClosed ((fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z}) :=
    (isClosed_Ici (a := (0 : ℂ))).preimage hcont
  have hsub : (ccSubmodule μ : Set (Lp ℂ 1 μ)) ⊆ (fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z} := by
    intro K hK
    obtain ⟨f, hfc, hfs, hf⟩ := (mem_ccSubmodule_iff μ).mp hK
    have hrw : K = toLpCc μ f hfc hfs := Lp.ext (hf.trans (coeFn_toLpCc μ f hfc hfs).symm)
    show 0 ≤ posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)
    rw [hrw, L1star_toLpCc μ f hfc hfs,
      mulCLM_toLpCc μ (mstar f) f hfc.mstar hfs.mstar hfc hfs,
      posPairing_toLpCc μ hφ hφc _ _ _]
    exact hφ.integral_mconv_mstar_mul_nonneg μ hφc hfc hfs
  have huniv : (Set.univ : Set (Lp ℂ 1 μ)) ⊆ (fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z} := by
    rw [← (dense_ccSubmodule μ).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ F)

end PosPairing

/-! ### Cauchy–Schwarz for the positive sesquilinear form -/

section CauchySchwarz

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

/-- **Cauchy–Schwarz** for the sesquilinear form `B X Y = posPairing (X⋆ * Y)`:
`‖B F K‖² ≤ (B F F).re * (B K K).re`.  Proved by the classical discriminant argument;
no inner-product-space structure is introduced. -/
theorem norm_posPairing_mul_sq_le (F K : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc (mulCLM μ (L1star μ F) K)‖ ^ 2
      ≤ (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re
        * (posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)).re := by
  set B : Lp ℂ 1 μ → Lp ℂ 1 μ → ℂ :=
    fun X Y => posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y) with hBdef
  show ‖B F K‖ ^ 2 ≤ (B F F).re * (B K K).re
  have hBpos : ∀ X, 0 ≤ B X X := fun X => posPairing_star_mul_self_nonneg μ hφ hφc X
  have hBconj : ∀ X Y, conj (B X Y) = B Y X := by
    intro X Y
    calc conj (B X Y) = posPairing μ hφ hφc (L1star μ (mulCLM μ (L1star μ X) Y)) :=
          (posPairing_L1star μ hφ hφc _).symm
      _ = B Y X := by
          show posPairing μ hφ hφc (L1star μ (mulCLM μ (L1star μ X) Y))
            = posPairing μ hφ hφc (mulCLM μ (L1star μ Y) X)
          rw [L1star_mulCLM μ, L1star_L1star μ, mulCLM_comm μ]
  have hBsmul_left : ∀ (c : ℂ) (X Y : Lp ℂ 1 μ), B (c • X) Y = conj c * B X Y := by
    intro c X Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ (c • X)) Y)
      = conj c * posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y)
    rw [L1star_smul μ, map_smul, smul_apply, map_smul, smul_eq_mul]
  have hBsmul_right : ∀ (c : ℂ) (X Y : Lp ℂ 1 μ), B X (c • Y) = c * B X Y := by
    intro c X Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ X) (c • Y))
      = c * posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y)
    rw [map_smul, map_smul, smul_eq_mul]
  have hBadd_left : ∀ X X' Y : Lp ℂ 1 μ, B (X + X') Y = B X Y + B X' Y := by
    intro X X' Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ (X + X')) Y) = _
    rw [L1star_add μ, map_add, add_apply, map_add]
  have hBadd_right : ∀ X Y Y' : Lp ℂ 1 μ, B X (Y + Y') = B X Y + B X Y' := by
    intro X Y Y'
    show posPairing μ hφ hφc (mulCLM μ (L1star μ X) (Y + Y')) = _
    rw [map_add, map_add]
  have hFF : 0 ≤ (B F F).re := (Complex.nonneg_iff.mp (hBpos F)).1
  have hKK : 0 ≤ (B K K).re := (Complex.nonneg_iff.mp (hBpos K)).1
  rcases eq_or_ne (B F K) 0 with hz | hz
  · rw [hz, norm_zero]
    simpa using mul_nonneg hFF hKK
  · have hznorm : 0 < ‖B F K‖ := norm_pos_iff.mpr hz
    set z : ℂ := B F K with hzdef
    set u : ℂ := conj z / ((‖z‖ : ℝ) : ℂ) with hudef
    have hu_norm : ‖u‖ = 1 := by
      rw [hudef, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z), div_self hznorm.ne']
    have huz : u * z = ((‖z‖ : ℝ) : ℂ) := by
      rw [hudef, div_mul_eq_mul_div]
      rw [show conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      rw [show ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) by
        push_cast; ring]
      rw [mul_div_assoc, div_self (by exact_mod_cast hznorm.ne'), mul_one]
    have huu : conj u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      norm_num
    set W : Lp ℂ 1 μ := u • K with hWdef
    have hBFW : B F W = ((‖z‖ : ℝ) : ℂ) := by
      rw [hWdef, hBsmul_right, ← hzdef]
      exact huz
    have hBWF : B W F = ((‖z‖ : ℝ) : ℂ) := by
      rw [← hBconj F W, hBFW, Complex.conj_ofReal]
    have hBWW : B W W = B K K := by
      rw [hWdef, hBsmul_left, hBsmul_right, ← mul_assoc, huu, one_mul]
    -- the nonnegative quadratic in a real variable `t`
    have hquad : ∀ t : ℝ,
        0 ≤ (B K K).re * (t * t) + 2 * ‖z‖ * t + (B F F).re := by
      intro t
      have h0 := hBpos ((t : ℂ) • W + F)
      have hexp : B ((t : ℂ) • W + F) ((t : ℂ) • W + F)
          = (t : ℂ) * ((t : ℂ) * B K K)
            + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + B F F)) := by
        have e1 : B ((t : ℂ) • W + F) ((t : ℂ) • W + F)
            = B ((t : ℂ) • W) ((t : ℂ) • W + F) + B F ((t : ℂ) • W + F) :=
          hBadd_left _ _ _
        have e2 : B ((t : ℂ) • W) ((t : ℂ) • W + F)
            = B ((t : ℂ) • W) ((t : ℂ) • W) + B ((t : ℂ) • W) F := hBadd_right _ _ _
        have e3 : B F ((t : ℂ) • W + F) = B F ((t : ℂ) • W) + B F F := hBadd_right _ _ _
        have e4 : B ((t : ℂ) • W) ((t : ℂ) • W) = conj (t : ℂ) * ((t : ℂ) * B W W) := by
          rw [hBsmul_left, hBsmul_right]
        have e5 : B ((t : ℂ) • W) F = conj (t : ℂ) * B W F := hBsmul_left _ _ _
        have e6 : B F ((t : ℂ) • W) = (t : ℂ) * B F W := hBsmul_right _ _ _
        rw [e1, e2, e3, e4, e5, e6, Complex.conj_ofReal, hBWW, hBWF, hBFW]
        ring
      rw [hexp] at h0
      have hre := (Complex.nonneg_iff.mp h0).1
      have hcompute : ((t : ℂ) * ((t : ℂ) * B K K)
          + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + B F F))).re
          = (B K K).re * (t * t) + 2 * ‖z‖ * t + (B F F).re := by
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        ring
      rw [hcompute] at hre
      exact hre
    have hd := discrim_le_zero hquad
    rw [discrim] at hd
    show ‖z‖ ^ 2 ≤ (B F F).re * (B K K).re
    nlinarith [hd]

end CauchySchwarz

/-! ### The first bound: `‖posPairing F‖² ≤ (φ 1).re * (posPairing (F⋆ * F)).re` -/

section FirstBound

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

/-- **The approximate-identity bound**: for every `F ∈ L¹(G)`,
`‖posPairing F‖² ≤ (φ 1).re * (posPairing (F⋆ * F)).re`. -/
theorem norm_posPairing_sq_le (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ^ 2
      ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  have hFF0 : 0 ≤ (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
    (Complex.nonneg_iff.mp (posPairing_star_mul_self_nonneg μ hφ hφc F)).1
  set R : ℝ :=
    Real.sqrt ((φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re) with hRdef
  -- Step 1: for every ε > 0, `‖posPairing F‖ ≤ (φ 1).re * ε + R`.
  have key : ∀ ε : ℝ, 0 < ε → ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ε + R := by
    intro ε hε
    obtain ⟨U, hU, hUprop⟩ := L1G.exists_bump_mul_close μ (L1G.ofLp μ F) hε
    have hU' : U ∩ U⁻¹ ∈ nhds (1 : G) := Filter.inter_mem hU (inv_mem_nhds_one G hU)
    obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ (U ∩ U⁻¹) hU'
    -- the reflected bump `h'` = `x ↦ h x⁻¹`, again a normalized bump supported in `U`
    have hh'c : Continuous fun x : G => h x⁻¹ := hhc.comp continuous_inv
    have hsupp' : tsupport (fun x : G => h x⁻¹) = (tsupport h)⁻¹ := by
      have hs : support (fun x : G => h x⁻¹) = (support h)⁻¹ := by
        ext x
        simp only [mem_support, Set.mem_inv]
      unfold tsupport
      rw [hs, ← inv_closure]
    have hh's : HasCompactSupport fun x : G => h x⁻¹ := by
      have hcomp := IsCompact.inv (hhs : IsCompact (tsupport h))
      rwa [← hsupp'] at hcomp
    have hh'0 : ∀ x : G, 0 ≤ h x⁻¹ := fun x => hh0 x⁻¹
    have hh'supp : tsupport (fun x : G => h x⁻¹) ⊆ U := by
      rw [hsupp']
      intro x hx
      have h1 : x⁻¹ ∈ U ∩ U⁻¹ := hhsupp (Set.mem_inv.mp hx)
      have h2 : x⁻¹ ∈ U⁻¹ := h1.2
      rwa [Set.mem_inv, inv_inv] at h2
    have hh'int : ∫ x, h x⁻¹ ∂μ = 1 := (integral_inv_eq_self h μ).trans hhint
    -- the `L¹` class of the complexified bump
    set H : Lp ℂ 1 μ := toLpCc μ (fun x => ((h x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hhc) (hhs.comp_left Complex.ofReal_zero) with hHdef
    have hHnorm : ‖H‖ = 1 := L1G.norm_bump μ h hhc hhs hh0 hhint
    have hstarH : L1star μ H = toLpCc μ (fun x => ((h x⁻¹ : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp hh'c) (hh's.comp_left Complex.ofReal_zero) := by
      rw [hHdef, L1star_toLpCc]
      refine toLpCc_congr μ _ _ _ _ ?_
      funext x
      show conj ((h x⁻¹ : ℝ) : ℂ) = ((h x⁻¹ : ℝ) : ℂ)
      exact Complex.conj_ofReal _
    -- the approximate-identity estimate transported to `mulCLM`
    have hclose : ‖mulCLM μ (L1star μ H) F - F‖ ≤ ε := by
      have hb := hUprop (fun x => h x⁻¹) hh'c hh's hh'0 hh'supp hh'int
      have heq : L1G.toLp μ (L1G.bump μ (fun x => h x⁻¹) hh'c hh's) = L1star μ H :=
        Eq.trans rfl hstarH.symm
      have he2 : L1G.toLp μ (L1G.bump μ (fun x => h x⁻¹) hh'c hh's * L1G.ofLp μ F)
          = mulCLM μ (L1star μ H) F := by
        rw [L1G.toLp_mul, heq, L1G.toLp_ofLp]
      calc ‖mulCLM μ (L1star μ H) F - F‖
          = ‖L1G.bump μ (fun x => h x⁻¹) hh'c hh's * L1G.ofLp μ F - L1G.ofLp μ F‖ := by
            rw [← he2]
            rfl
        _ ≤ ε := hb
    -- assemble the estimate
    have hsplit : posPairing μ hφ hφc F
        = posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)
          + posPairing μ hφ hφc (mulCLM μ (L1star μ H) F) := by
      rw [← map_add]
      congr 1
      abel
    have h1 : ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)‖ ≤ (φ 1).re * ε := by
      refine (norm_posPairing_apply_le μ hφ hφc _).trans ?_
      have h2 : ‖F - mulCLM μ (L1star μ H) F‖ ≤ ε := by
        rw [norm_sub_rev]
        exact hclose
      exact mul_le_mul_of_nonneg_left h2 hCφ0
    have h2 : ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ ≤ R := by
      have hcs := norm_posPairing_mul_sq_le μ hφ hφc H F
      have hHH : (posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)).re ≤ (φ 1).re := by
        calc (posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)).re
            ≤ ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ ≤ (φ 1).re * ‖mulCLM μ (L1star μ H) H‖ := norm_posPairing_apply_le μ hφ hφc _
          _ ≤ (φ 1).re * (‖L1star μ H‖ * ‖H‖) :=
              mul_le_mul_of_nonneg_left (norm_mulCLM_apply_le μ _ _) hCφ0
          _ = (φ 1).re := by rw [norm_L1star μ, hHnorm, one_mul, mul_one]
      have hsq : ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ ^ 2
          ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
        hcs.trans (mul_le_mul_of_nonneg_right hHH hFF0)
      rw [hRdef]
      exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hCφ0 hFF0)).mpr hsq
    calc ‖posPairing μ hφ hφc F‖
        = ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)
            + posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ := by rw [← hsplit]
      _ ≤ ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)‖
            + ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ := norm_add_le _ _
      _ ≤ (φ 1).re * ε + R := add_le_add h1 h2
  -- Step 2: let ε → 0.
  have hle : ‖posPairing μ hφ hφc F‖ ≤ R := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have hεp : 0 < ε' / ((φ 1).re + 1) := by positivity
    refine (key _ hεp).trans ?_
    have h3 : (φ 1).re / ((φ 1).re + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : (φ 1).re * (ε' / ((φ 1).re + 1)) ≤ ε' := by
      calc (φ 1).re * (ε' / ((φ 1).re + 1))
          = ((φ 1).re / ((φ 1).re + 1)) * ε' := by ring
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right h3 hε'.le
        _ = ε' := one_mul ε'
    linarith
  -- Step 3: square.
  calc ‖posPairing μ hφ hφc F‖ ^ 2
      ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
        Real.sq_sqrt (mul_nonneg hCφ0 hFF0)

end FirstBound

/-! ### Convolution-power bookkeeping in `L1G` -/

section NpowHelpers

/-- Convolution powers multiply: `F^(a+1) * F^(b+1) = F^(a+b+2)` in `npow` indexing. -/
theorem L1G.npow_mul_npow (Q : L1G μ) (a b : ℕ) :
    L1G.npow μ Q a * L1G.npow μ Q b = L1G.npow μ Q (a + b + 1) := by
  induction a with
  | zero =>
    rw [L1G.npow_zero, Nat.zero_add, ← L1G.npow_succ]
  | succ a ih =>
    calc L1G.npow μ Q (a + 1) * L1G.npow μ Q b
        = Q * L1G.npow μ Q a * L1G.npow μ Q b := by rw [L1G.npow_succ]
      _ = Q * (L1G.npow μ Q a * L1G.npow μ Q b) := mul_assoc _ _ _
      _ = Q * L1G.npow μ Q (a + b + 1) := by rw [ih]
      _ = L1G.npow μ Q (a + b + 1 + 1) := (L1G.npow_succ μ Q (a + b + 1)).symm
      _ = L1G.npow μ Q (a + 1 + b + 1) := by
          congr 1
          omega

/-- The star involution acts on convolution powers through the base. -/
theorem L1G.star_npow (Q : L1G μ) (n : ℕ) :
    star (L1G.npow μ Q n) = L1G.npow μ (star Q) n := by
  induction n with
  | zero => rw [L1G.npow_zero, L1G.npow_zero]
  | succ n ih =>
    rw [L1G.npow_succ, star_mul, ih, mul_comm, L1G.npow_succ]

end NpowHelpers

/-! ### The fundamental bound: `‖posPairing F‖ ≤ (φ 1).re * ‖𝓕F‖_∞` -/

section FourierBound

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

/-- **The fundamental spectral bound.**  For every `F ∈ L¹(G)`,

`‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ‖𝓕F‖_∞`.

The proof iterates the Cauchy–Schwarz bound `norm_posPairing_sq_le` along the convolution
powers `P^(2^n)` of `P = F⋆ * F` (which is star-self-adjoint) and controls
`‖P^(2^n)‖^(2^{-n})` by the Gelfand spectral-radius formula
(`L1G.exists_norm_npow_rpow_le`), with `‖𝓕P‖_∞ ≤ ‖𝓕F‖_∞²`. -/
theorem norm_posPairing_le_fourier (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ‖L1G.fourierC0 μ (L1G.ofLp μ F)‖ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  set F' : L1G μ := L1G.ofLp μ F with hF'def
  set P' : L1G μ := star F' * F' with hP'def
  set C0 : ℝ := ‖L1G.fourierC0 μ F'‖ with hC0def
  have hC00 : 0 ≤ C0 := norm_nonneg _
  -- the sequence of norms along the powers `P'^(2^k)`
  set a : ℕ → ℝ :=
    fun k => ‖posPairing μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))‖ with hadef
  have ha0 : ∀ k, 0 ≤ a k := fun k => norm_nonneg _
  -- `P'` is star-self-adjoint, hence so are all its powers
  have hPstar : star P' = P' := by
    rw [hP'def, star_mul, star_star]
  have hXstar : ∀ m : ℕ, star (L1G.npow μ P' m) = L1G.npow μ P' m := fun m => by
    rw [L1G.star_npow, hPstar]
  -- the recurrence `a k ^ 2 ≤ Cφ * a (k+1)`
  have hstep : ∀ k, a k ^ 2 ≤ (φ 1).re * a (k + 1) := by
    intro k
    have h5 := norm_posPairing_sq_le μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
    have hL1s : L1star μ (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
        = L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)) := by
      have hst := congrArg (L1G.toLp μ) (hXstar (2 ^ k - 1))
      rwa [L1G.star_def, L1G.toLp_ofLp] at hst
    have hidx : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
    have hmul : mulCLM μ (L1star μ (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1))))
        (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
        = L1G.toLp μ (L1G.npow μ P' (2 ^ (k + 1) - 1)) := by
      rw [hL1s, ← L1G.toLp_mul, L1G.npow_mul_npow, hidx]
    rw [hmul] at h5
    refine h5.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCφ0
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  -- the iterated bound `a 0 ^ (2^k) ≤ Cφ ^ (2^k - 1) * a k`
  have hiter : ∀ k, a 0 ^ (2 ^ k) ≤ (φ 1).re ^ (2 ^ k - 1) * a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a 0 ^ (2 ^ (k + 1)) = (a 0 ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have h2 : (a 0 ^ (2 ^ k)) ^ 2 ≤ ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (ha0 0) _) ih 2
      have h3 : ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2
          = (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2 := by
        rw [mul_pow, ← pow_mul]
      have h4 : (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2
          ≤ (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1)) :=
        mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hCφ0 _)
      have h5 : (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1))
          = (φ 1).re ^ ((2 ^ k - 1) * 2 + 1) * a (k + 1) := by
        rw [pow_succ]
        ring
      have h6 : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
        have hq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
      calc a 0 ^ (2 ^ (k + 1)) = (a 0 ^ (2 ^ k)) ^ 2 := h1
        _ ≤ ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2 := h2
        _ = (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2 := h3
        _ ≤ (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1)) := h4
        _ = (φ 1).re ^ ((2 ^ k - 1) * 2 + 1) * a (k + 1) := h5
        _ = (φ 1).re ^ (2 ^ (k + 1) - 1) * a (k + 1) := by rw [h6]
  -- the trivial bound `a k ≤ Cφ * ‖P'^(2^k)‖`
  have hbound : ∀ k, a k ≤ (φ 1).re * ‖L1G.npow μ P' (2 ^ k - 1)‖ := by
    intro k
    have h1 := norm_posPairing_apply_le μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
    rwa [L1G.norm_toLp] at h1
  -- the uniform Fourier bound for `P'`
  have hfourier : ∀ χ : PontryaginDual G, ‖L1G.fourier μ P' χ‖ ≤ C0 ^ 2 := by
    intro χ
    rw [hP'def, L1G.fourier_mul, L1G.fourier_star, norm_mul, RCLike.norm_conj]
    have h1 : ‖L1G.fourier μ F' χ‖ ≤ C0 := by
      have h2 := ZeroAtInftyContinuousMap.norm_apply_le (L1G.fourierC0 μ F') χ
      rwa [L1G.coe_fourierC0] at h2
    calc ‖L1G.fourier μ F' χ‖ * ‖L1G.fourier μ F' χ‖
        ≤ C0 * C0 := mul_le_mul h1 h1 (norm_nonneg _) hC00
      _ = C0 ^ 2 := (pow_two C0).symm
  -- for every ε > 0, `a 0 ≤ Cφ * (C0² + ε)`
  have hkey : ∀ ε : ℝ, 0 < ε → a 0 ≤ (φ 1).re * (C0 ^ 2 + ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := L1G.exists_norm_npow_rpow_le μ P' (sq_nonneg C0) hfourier hε
    have hkN : 2 ^ N - 1 ≥ N := by
      have := Nat.lt_two_pow_self (n := N)
      omega
    have h6 := hN (2 ^ N - 1) hkN
    have hone : (1 : ℕ) ≤ 2 ^ N := Nat.two_pow_pos N
    have hcast : ((2 ^ N - 1 : ℕ) : ℝ) + 1 = ((2 ^ N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hone, Nat.cast_one]
      ring
    rw [hcast] at h6
    have hM0 : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos N
    -- convert the rpow bound into a plain power bound
    have hyM : ‖L1G.npow μ P' (2 ^ N - 1)‖ ≤ (C0 ^ 2 + ε) ^ (2 ^ N : ℕ) := by
      have h7 : (‖L1G.npow μ P' (2 ^ N - 1)‖ ^ ((1 : ℝ) / ((2 ^ N : ℕ) : ℝ)))
            ^ (((2 ^ N : ℕ) : ℝ)) ≤ (C0 ^ 2 + ε) ^ (((2 ^ N : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h6 hM0.le
      rw [← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hM0.ne', Real.rpow_one,
        Real.rpow_natCast] at h7
      exact h7
    have hchain : a 0 ^ (2 ^ N) ≤ ((φ 1).re * (C0 ^ 2 + ε)) ^ (2 ^ N) := by
      calc a 0 ^ (2 ^ N)
          ≤ (φ 1).re ^ (2 ^ N - 1) * a N := hiter N
        _ ≤ (φ 1).re ^ (2 ^ N - 1) * ((φ 1).re * ‖L1G.npow μ P' (2 ^ N - 1)‖) :=
            mul_le_mul_of_nonneg_left (hbound N) (pow_nonneg hCφ0 _)
        _ = (φ 1).re ^ (2 ^ N - 1 + 1) * ‖L1G.npow μ P' (2 ^ N - 1)‖ := by
            rw [pow_succ]
            ring
        _ = (φ 1).re ^ (2 ^ N) * ‖L1G.npow μ P' (2 ^ N - 1)‖ := by
            rw [Nat.sub_add_cancel hone]
        _ ≤ (φ 1).re ^ (2 ^ N) * (C0 ^ 2 + ε) ^ (2 ^ N) :=
            mul_le_mul_of_nonneg_left hyM (pow_nonneg hCφ0 _)
        _ = ((φ 1).re * (C0 ^ 2 + ε)) ^ (2 ^ N) := (mul_pow _ _ _).symm
    exact le_of_pow_le_pow_left₀ (Nat.two_pow_pos N).ne'
      (mul_nonneg hCφ0 (add_nonneg (sq_nonneg C0) hε.le)) hchain
  -- pass to the limit ε → 0
  have ha0C : a 0 ≤ (φ 1).re * C0 ^ 2 := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have hεp : 0 < ε' / ((φ 1).re + 1) := by positivity
    refine (hkey _ hεp).trans ?_
    have h3 : (φ 1).re / ((φ 1).re + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : (φ 1).re * (ε' / ((φ 1).re + 1)) ≤ ε' := by
      calc (φ 1).re * (ε' / ((φ 1).re + 1))
          = ((φ 1).re / ((φ 1).re + 1)) * ε' := by ring
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right h3 hε'.le
        _ = ε' := one_mul ε'
    calc (φ 1).re * (C0 ^ 2 + ε' / ((φ 1).re + 1))
        = (φ 1).re * C0 ^ 2 + (φ 1).re * (ε' / ((φ 1).re + 1)) := by ring
      _ ≤ (φ 1).re * C0 ^ 2 + ε' := by linarith
  -- identify `a 0` and conclude
  have hA0 : a 0 = ‖posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)‖ := by
    have h1 : (2 ^ 0 - 1 : ℕ) = 0 := by norm_num
    have h2 : L1G.toLp μ (L1G.npow μ P' (2 ^ 0 - 1)) = mulCLM μ (L1star μ F) F := by
      rw [h1, L1G.npow_zero, hP'def, L1G.toLp_mul, L1G.star_def, L1G.toLp_ofLp, hF'def,
        L1G.toLp_ofLp]
    show ‖posPairing μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ 0 - 1)))‖ = _
    rw [h2]
  have hsq := norm_posPairing_sq_le μ hφ hφc F
  have hre_le : (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re ≤ a 0 := by
    rw [hA0]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hfinal : ‖posPairing μ hφ hφc F‖ ^ 2 ≤ ((φ 1).re * C0) ^ 2 := by
    calc ‖posPairing μ hφ hφc F‖ ^ 2
        ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re := hsq
      _ ≤ (φ 1).re * a 0 := mul_le_mul_of_nonneg_left hre_le hCφ0
      _ ≤ (φ 1).re * ((φ 1).re * C0 ^ 2) := mul_le_mul_of_nonneg_left ha0C hCφ0
      _ = ((φ 1).re * C0) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hCφ0 hC00) hfinal

end FourierBound

/-! ### Algebraic lemmas for `C_c` classes and their transforms -/

section CcAlgebra

/-- The bundled transform is additive in the function. -/
theorem _root_.PontryaginDual.ccFourierC0_add {f g : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ccFourierC0 μ (f + g) (hfc.add hgc) (hfs.add hgs)
      = ccFourierC0 μ f hfc hfs + ccFourierC0 μ g hgc hgs := by
  ext χ
  rw [ZeroAtInftyContinuousMap.add_apply]
  exact congrFun (fourierTransform_add μ (hfc.integrable_of_hasCompactSupport hfs)
    (hgc.integrable_of_hasCompactSupport hgs)) χ

/-- The bundled transform is homogeneous in the function. -/
theorem _root_.PontryaginDual.ccFourierC0_smul (c : ℂ) {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ccFourierC0 μ (c • f) (hfc.const_smul c) (hfs.mono (support_const_smul_subset c f))
      = c • ccFourierC0 μ f hfc hfs := by
  ext χ
  rw [ZeroAtInftyContinuousMap.smul_apply]
  exact congrFun (fourierTransform_smul μ c f) χ

/-- The bundled transform of the zero function is zero. -/
theorem _root_.PontryaginDual.ccFourierC0_zero :
    ccFourierC0 μ (0 : G → ℂ) continuous_const HasCompactSupport.zero = 0 := by
  ext χ
  rw [ZeroAtInftyContinuousMap.zero_apply]
  show fourierTransform μ (0 : G → ℂ) χ = 0
  rw [fourierTransform_apply]
  simp

/-- The bundled transform intertwines `mstar` and the star of `C₀`. -/
theorem _root_.PontryaginDual.ccFourierC0_star {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    star (ccFourierC0 μ f hfc hfs) = ccFourierC0 μ (mstar f) hfc.mstar hfs.mstar := by
  ext χ
  rw [ZeroAtInftyContinuousMap.star_apply]
  show star (fourierTransform μ f χ) = fourierTransform μ (mstar f) χ
  rw [fourierTransform_mstar μ f χ]
  rfl

/-- `C_c` classes add under `toLpCc`. -/
theorem toLpCc_add {f g : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    toLpCc μ (f + g) (hfc.add hgc) (hfs.add hgs)
      = toLpCc μ f hfc hfs + toLpCc μ g hgc hgs := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpCc μ (f + g) (hfc.add hgc) (hfs.add hgs),
    Lp.coeFn_add (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs),
    coeFn_toLpCc μ f hfc hfs, coeFn_toLpCc μ g hgc hgs] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]

/-- `C_c` classes rescale under `toLpCc`. -/
theorem toLpCc_smul (c : ℂ) {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    toLpCc μ (c • f) (hfc.const_smul c) (hfs.mono (support_const_smul_subset c f))
      = c • toLpCc μ f hfc hfs := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpCc μ (c • f) (hfc.const_smul c)
      (hfs.mono (support_const_smul_subset c f)),
    Lp.coeFn_smul c (toLpCc μ f hfc hfs), coeFn_toLpCc μ f hfc hfs] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]

/-- The bundled `C₀` Fourier transform of a `C_c` class agrees with the bundled transform
of the representative. -/
theorem fourierC0_ofLp_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    L1G.fourierC0 μ (L1G.ofLp μ (toLpCc μ f hfc hfs)) = ccFourierC0 μ f hfc hfs := by
  ext χ
  show L1G.fourier μ (L1G.ofLp μ (toLpCc μ f hfc hfs)) χ = fourierTransform μ f χ
  rw [L1G.fourier_ofLp_toLpCc μ f hfc hfs]

end CcAlgebra

/-! ### The Bochner functional on `C₀(Ĝ, ℂ)` -/

section BochnerCLM

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

/-- **Well-definedness of the descended functional**: two `C_c` functions with the same
Fourier transform have the same positive pairing.  This is the key consequence of the
fundamental bound `norm_posPairing_le_fourier`. -/
private theorem posPairing_toLpCc_congr {f g : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g)
    (h : ccFourierC0 μ f hfc hfs = ccFourierC0 μ g hgc hgs) :
    posPairing μ hφ hφc (toLpCc μ f hfc hfs) = posPairing μ hφ hφc (toLpCc μ g hgc hgs) := by
  have hfg : fourierTransform μ f = fourierTransform μ g := by
    have h2 := congrArg (fun v : C₀(PontryaginDual G, ℂ) => ⇑v) h
    simpa only [coe_ccFourierC0] using h2
  have hDae : ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) =ᵐ[μ] f - g := by
    filter_upwards [Lp.coeFn_sub (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs),
      coeFn_toLpCc μ f hfc hfs, coeFn_toLpCc μ g hgc hgs] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  have hzero : L1G.fourierC0 μ (L1G.ofLp μ (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs)) = 0 := by
    ext χ
    rw [ZeroAtInftyContinuousMap.zero_apply]
    show fourierTransform μ ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) χ = 0
    calc fourierTransform μ ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) χ
        = fourierTransform μ (f - g) χ := by rw [fourierTransform_congr_ae hDae]
      _ = (fourierTransform μ f - fourierTransform μ g) χ := by
          rw [fourierTransform_sub μ (hfc.integrable_of_hasCompactSupport hfs)
            (hgc.integrable_of_hasCompactSupport hgs)]
      _ = fourierTransform μ f χ - fourierTransform μ g χ := rfl
      _ = 0 := by rw [hfg, sub_self]
  have hD : posPairing μ hφ hφc (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) = 0 := by
    have h1 := norm_posPairing_le_fourier μ hφ hφc
      (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs)
    rw [hzero, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  rw [map_sub] at hD
  exact sub_eq_zero.mp hD

omit hφ hφc in
/-- The subspace of `C₀(Ĝ, ℂ)` of Fourier transforms of `C_c` functions, as a submodule
(the same carrier as `ccFourierSubalgebra`). -/
private def ccFourierSubmodule : Submodule ℂ C₀(PontryaginDual G, ℂ) where
  carrier := {u | ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
    u = ccFourierC0 μ f hfc hfs}
  add_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    exact ⟨f + g, hfc.add hgc, hfs.add hgs, (ccFourierC0_add μ hfc hfs hgc hgs).symm⟩
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, (ccFourierC0_zero μ).symm⟩
  smul_mem' := by
    rintro c u ⟨f, hfc, hfs, rfl⟩
    exact ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f),
      (ccFourierC0_smul μ c hfc hfs).symm⟩

omit hφ hφc in
private theorem coe_ccFourierSubmodule :
    (ccFourierSubmodule μ : Set C₀(PontryaginDual G, ℂ))
      = (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := rfl

omit hφ hφc in
private theorem dense_ccFourierSubmodule :
    Dense (ccFourierSubmodule μ : Set C₀(PontryaginDual G, ℂ)) := by
  rw [coe_ccFourierSubmodule]
  exact dense_ccFourierSubalgebra μ

omit hφ hφc in
private theorem denseRange_ccFourierSubtypeL :
    DenseRange ⇑(ccFourierSubmodule μ).subtypeL :=
  (dense_ccFourierSubmodule μ).denseRange_val

omit hφ hφc in
private theorem isUniformInducing_ccFourierSubtypeL :
    IsUniformInducing ⇑(ccFourierSubmodule μ).subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

omit hφ hφc in
private theorem ccFourierSubmodule_mem_def (u : ccFourierSubmodule μ) :
    ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
      (u : C₀(PontryaginDual G, ℂ)) = ccFourierC0 μ f hfc hfs := u.2

omit hφ hφc in
/-- A choice of `C_c` representative of an element of `ccFourierSubmodule`. -/
private def bochnerRep (u : ccFourierSubmodule μ) : G → ℂ :=
  (ccFourierSubmodule_mem_def μ u).choose

omit hφ hφc in
private theorem bochnerRep_continuous (u : ccFourierSubmodule μ) : Continuous (bochnerRep μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose

omit hφ hφc in
private theorem bochnerRep_hasCompactSupport (u : ccFourierSubmodule μ) :
    HasCompactSupport (bochnerRep μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose_spec.choose

omit hφ hφc in
private theorem ccFourierC0_bochnerRep (u : ccFourierSubmodule μ) :
    (u : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (bochnerRep μ u) (bochnerRep_continuous μ u)
          (bochnerRep_hasCompactSupport μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose_spec.choose_spec

/-- The value of the descended functional on the subspace of transforms. -/
private def bochnerVal (u : ccFourierSubmodule μ) : ℂ :=
  posPairing μ hφ hφc (toLpCc μ (bochnerRep μ u) (bochnerRep_continuous μ u)
    (bochnerRep_hasCompactSupport μ u))

private theorem bochnerVal_eq (u : ccFourierSubmodule μ) {f : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (h : (u : C₀(PontryaginDual G, ℂ)) = ccFourierC0 μ f hfc hfs) :
    bochnerVal μ hφ hφc u = posPairing μ hφ hφc (toLpCc μ f hfc hfs) :=
  posPairing_toLpCc_congr μ hφ hφc (bochnerRep_continuous μ u)
    (bochnerRep_hasCompactSupport μ u) hfc hfs
    ((ccFourierC0_bochnerRep μ u).symm.trans h)

private theorem bochnerVal_add (u v : ccFourierSubmodule μ) :
    bochnerVal μ hφ hφc (u + v) = bochnerVal μ hφ hφc u + bochnerVal μ hφ hφc v := by
  have hsum : ((u + v : ccFourierSubmodule μ) : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (bochnerRep μ u + bochnerRep μ v)
        ((bochnerRep_continuous μ u).add (bochnerRep_continuous μ v))
        ((bochnerRep_hasCompactSupport μ u).add (bochnerRep_hasCompactSupport μ v)) := by
    rw [Submodule.coe_add, ccFourierC0_bochnerRep μ u, ccFourierC0_bochnerRep μ v,
      ← ccFourierC0_add]
  rw [bochnerVal_eq μ hφ hφc (u + v) _ _ hsum, toLpCc_add, map_add]
  rfl

private theorem bochnerVal_smul (c : ℂ) (u : ccFourierSubmodule μ) :
    bochnerVal μ hφ hφc (c • u) = c * bochnerVal μ hφ hφc u := by
  have hcu : ((c • u : ccFourierSubmodule μ) : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (c • bochnerRep μ u)
        ((bochnerRep_continuous μ u).const_smul c)
        ((bochnerRep_hasCompactSupport μ u).mono
          (support_const_smul_subset c (bochnerRep μ u))) := by
    rw [Submodule.coe_smul, ccFourierC0_bochnerRep μ u, ← ccFourierC0_smul]
  rw [bochnerVal_eq μ hφ hφc (c • u) _ _ hcu, toLpCc_smul, map_smul]
  rfl

private theorem norm_bochnerVal_le (u : ccFourierSubmodule μ) :
    ‖bochnerVal μ hφ hφc u‖ ≤ (φ 1).re * ‖u‖ := by
  have h1 := norm_posPairing_le_fourier μ hφ hφc
    (toLpCc μ (bochnerRep μ u) (bochnerRep_continuous μ u)
      (bochnerRep_hasCompactSupport μ u))
  rw [fourierC0_ofLp_toLpCc, ← ccFourierC0_bochnerRep μ u, ← Submodule.coe_norm] at h1
  exact h1

local instance ccFourierNormedAddCommGroup :
    NormedAddCommGroup (ccFourierSubmodule μ) := (ccFourierSubmodule μ).normedAddCommGroup

local instance ccFourierComplexNormedSpace :
    NormedSpace ℂ (ccFourierSubmodule μ) := (ccFourierSubmodule μ).normedSpace

set_option maxHeartbeats 1000000 in
/-- The descended functional on the subspace of transforms, as a continuous linear map. -/
private def bochnerSubCLM : ccFourierSubmodule μ →L[ℂ] ℂ := by
  let linear : ccFourierSubmodule μ →ₗ[ℂ] ℂ :=
    { toFun := bochnerVal μ hφ hφc
      map_add' := bochnerVal_add μ hφ hφc
      map_smul' := fun c u => by
        rw [RingHom.id_apply, smul_eq_mul]
        exact bochnerVal_smul μ hφ hφc c u }
  apply LinearMap.mkContinuous linear ((φ 1).re)
  intro x
  change ‖bochnerVal μ hφ hφc x‖ ≤ (φ 1).re * ‖x‖
  exact norm_bochnerVal_le μ hφ hφc x

/-- **The Bochner functional**: the continuous linear functional on `C₀(Ĝ, ℂ)` obtained by
extending `f ↦ ∫ x, f x * φ x ∂μ` along the Fourier transform, using the density of `C_c`
transforms. -/
def bochnerCLM : C₀(PontryaginDual G, ℂ) →L[ℂ] ℂ :=
  (bochnerSubCLM μ hφ hφc).extend (ccFourierSubmodule μ).subtypeL

private theorem bochnerCLM_coe (u : ccFourierSubmodule μ) :
    bochnerCLM μ hφ hφc (u : C₀(PontryaginDual G, ℂ)) = bochnerVal μ hφ hφc u := by
  have h := (bochnerSubCLM μ hφ hφc).extend_eq (denseRange_ccFourierSubtypeL μ)
    (isUniformInducing_ccFourierSubtypeL μ) u
  rw [Submodule.subtypeL_apply] at h
  exact h

/-- **Agreement**: on the Fourier transform of a `C_c` function, the Bochner functional is
the positive pairing: `bochnerCLM (𝓕f) = ∫ x, f x * φ x ∂μ`. -/
theorem bochnerCLM_ccFourierC0 (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs) = ∫ x, f x * φ x ∂μ := by
  have hmem : ccFourierC0 μ f hfc hfs ∈ ccFourierSubmodule μ := ⟨f, hfc, hfs, rfl⟩
  have h := bochnerCLM_coe μ hφ hφc ⟨ccFourierC0 μ f hfc hfs, hmem⟩
  rw [bochnerVal_eq μ hφ hφc _ hfc hfs rfl, posPairing_toLpCc μ hφ hφc f hfc hfs] at h
  exact h

/-- The Bochner functional inherits the norm bound `(φ 1).re` from the fundamental bound. -/
theorem norm_bochnerCLM_apply_le (u : C₀(PontryaginDual G, ℂ)) :
    ‖bochnerCLM μ hφ hφc u‖ ≤ (φ 1).re * ‖u‖ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  have hnorm : ‖bochnerCLM μ hφ hφc‖ ≤ (φ 1).re := by
    have he : ∀ x : ccFourierSubmodule μ,
        ‖x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖(ccFourierSubmodule μ).subtypeL x‖ := by
      intro x
      rw [NNReal.coe_one, one_mul, Submodule.subtypeL_apply, Submodule.coe_norm]
    have h1 := (bochnerSubCLM μ hφ hφc).opNorm_extend_le (N := 1)
      (denseRange_ccFourierSubtypeL μ) he
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans (LinearMap.mkContinuous_norm_le _ hCφ0
      (fun x => norm_bochnerVal_le μ hφ hφc x))
  calc ‖bochnerCLM μ hφ hφc u‖
      ≤ ‖bochnerCLM μ hφ hφc‖ * ‖u‖ := (bochnerCLM μ hφ hφc).le_opNorm u
    _ ≤ (φ 1).re * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)

/-- The Bochner functional intertwines the star of `C₀` with complex conjugation. -/
theorem bochnerCLM_star (u : C₀(PontryaginDual G, ℂ)) :
    bochnerCLM μ hφ hφc (star u) = conj (bochnerCLM μ hφ hφc u) := by
  have heq : (fun u : C₀(PontryaginDual G, ℂ) => bochnerCLM μ hφ hφc (star u))
      = fun u => conj (bochnerCLM μ hφ hφc u) := by
    refine Continuous.ext_on (dense_ccFourierSubalgebra μ)
      ((bochnerCLM μ hφ hφc).continuous.comp continuous_star)
      (Complex.continuous_conj.comp (bochnerCLM μ hφ hφc).continuous) ?_
    rintro u ⟨f, hfc, hfs, rfl⟩
    show bochnerCLM μ hφ hφc (star (ccFourierC0 μ f hfc hfs))
      = conj (bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs))
    rw [ccFourierC0_star μ hfc hfs, bochnerCLM_ccFourierC0 μ hφ hφc (mstar f) hfc.mstar
      hfs.mstar, bochnerCLM_ccFourierC0 μ hφ hφc f hfc hfs]
    calc ∫ x, mstar f x * φ x ∂μ
        = posPairing μ hφ hφc (toLpCc μ (mstar f) hfc.mstar hfs.mstar) :=
          (posPairing_toLpCc μ hφ hφc (mstar f) hfc.mstar hfs.mstar).symm
      _ = posPairing μ hφ hφc (L1star μ (toLpCc μ f hfc hfs)) := by
          rw [L1star_toLpCc]
      _ = conj (posPairing μ hφ hφc (toLpCc μ f hfc hfs)) :=
          posPairing_L1star μ hφ hφc _
      _ = conj (∫ x, f x * φ x ∂μ) := by rw [posPairing_toLpCc μ hφ hφc f hfc hfs]
  exact congrFun heq u

/-- **Positivity of the Bochner functional**: it is nonnegative (in `ComplexOrder`) on
functions with nonnegative values, by the square-root trick and positivity on star-squares
of transforms. -/
theorem bochnerCLM_nonneg {γ : C₀(PontryaginDual G, ℂ)} (hγ : ∀ χ, 0 ≤ γ χ) :
    0 ≤ bochnerCLM μ hφ hφc γ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  -- the square root of `γ`
  have hwc : Continuous fun χ : PontryaginDual G => Real.sqrt ((γ χ).re) :=
    Real.continuous_sqrt.comp (Complex.continuous_re.comp (map_continuous γ))
  have hwz : Tendsto (fun χ : PontryaginDual G => ((Real.sqrt ((γ χ).re) : ℝ) : ℂ))
      (cocompact (PontryaginDual G)) (nhds 0) := by
    have h1 : Tendsto ⇑γ (cocompact (PontryaginDual G)) (nhds 0) := γ.zero_at_infty'
    have h2 : Tendsto (fun χ : PontryaginDual G => (γ χ).re)
        (cocompact (PontryaginDual G)) (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h1
    have h3 : Tendsto (fun χ : PontryaginDual G => Real.sqrt ((γ χ).re))
        (cocompact (PontryaginDual G)) (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h3
  set W : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun χ => ((Real.sqrt ((γ χ).re) : ℝ) : ℂ), Complex.continuous_ofReal.comp hwc⟩,
      hwz⟩ with hWdef
  have hγW : γ = star W * W := by
    ext χ
    rw [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply]
    show γ χ = star ((Real.sqrt ((γ χ).re) : ℝ) : ℂ) * ((Real.sqrt ((γ χ).re) : ℝ) : ℂ)
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp (hγ χ)
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
    exact Complex.ext rfl (by rw [Complex.ofReal_im, ← h2])
  -- approximate `W` by transforms and take a limit of nonnegative values: the target value
  -- lies in the closure of the closed set of nonnegative complex numbers (`isClosed_Ici`
  -- for the scoped `ComplexOrder`, whose topology is order-closed).
  suffices key : ∀ ε : ℝ, 0 < ε →
      ∃ w : ℂ, 0 ≤ w ∧ ‖bochnerCLM μ hφ hφc γ - w‖ ≤ ε by
    have hz : bochnerCLM μ hφ hφc γ ∈ closure (Set.Ici (0 : ℂ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw0, hwd⟩ := key (ε / 2) (half_pos hε)
      exact ⟨w, hw0, lt_of_le_of_lt (by rwa [dist_eq_norm]) (half_lt_self hε)⟩
    simpa using isClosed_Ici.closure_subset hz
  intro ε hε
  have hMW1 : (0 : ℝ) < 2 * ‖W‖ + 1 := by positivity
  have hden : (0 : ℝ) < ((φ 1).re + 1) * (2 * ‖W‖ + 1) := by positivity
  set δ : ℝ := min 1 (ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1))) with hδdef
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε hden)
  obtain ⟨f, hfc, hfs, hfd⟩ := exists_cc_fourier_close μ W hδpos
  set u : C₀(PontryaginDual G, ℂ) := ccFourierC0 μ f hfc hfs with hudef
  -- `star u * u` is close to `γ = star W * W`
  have huW : ‖u - W‖ ≤ δ := hfd
  have hu_norm : ‖u‖ ≤ ‖W‖ + δ := by
    calc ‖u‖ = ‖(u - W) + W‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - W‖ + ‖W‖ := norm_add_le _ _
      _ ≤ ‖W‖ + δ := by linarith
  have hclose : ‖star u * u - γ‖ ≤ δ * (2 * ‖W‖ + 1) := by
    rw [hγW]
    have hdecomp : star u * u - star W * W
        = star u * (u - W) + (star u - star W) * W := by
      rw [mul_sub, sub_mul]
      abel
    calc ‖star u * u - star W * W‖
        = ‖star u * (u - W) + (star u - star W) * W‖ := by rw [hdecomp]
      _ ≤ ‖star u * (u - W)‖ + ‖(star u - star W) * W‖ := norm_add_le _ _
      _ ≤ ‖star u‖ * ‖u - W‖ + ‖star u - star W‖ * ‖W‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖u‖ * ‖u - W‖ + ‖u - W‖ * ‖W‖ := by
          have huStar : ‖star u‖ = ‖u‖ := norm_star u
          have hSubStar : ‖star (u - W)‖ = ‖u - W‖ := norm_star (u - W)
          have hStarSub : star (u - W) = star u - star W := star_sub u W
          rw [huStar, ← hStarSub, hSubStar]
      _ ≤ (‖W‖ + δ) * δ + δ * ‖W‖ := by
          have h1 : ‖u‖ * ‖u - W‖ ≤ (‖W‖ + δ) * δ :=
            mul_le_mul hu_norm huW (norm_nonneg _) (by positivity)
          have h2 : ‖u - W‖ * ‖W‖ ≤ δ * ‖W‖ :=
            mul_le_mul_of_nonneg_right huW (norm_nonneg _)
          linarith
      _ ≤ δ * (2 * ‖W‖ + 1) := by
          have hδ1 : δ ≤ 1 := min_le_left _ _
          nlinarith [hδpos.le, norm_nonneg W]
  -- the approximating value is nonnegative
  refine ⟨bochnerCLM μ hφ hφc (star u * u), ?_, ?_⟩
  · have hmul : star u * u = ccFourierC0 μ (mconv μ (mstar f) f)
        ((hfc.mstar).mconv μ hfs.mstar hfc hfs) (hfs.mstar.mconv μ hfs) := by
      ext χ
      rw [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply]
      show star (fourierTransform μ f χ) * fourierTransform μ f χ
        = fourierTransform μ (mconv μ (mstar f) f) χ
      rw [fourierTransform_mconv μ hfc.mstar hfs.mstar hfc hfs χ,
        fourierTransform_mstar μ f χ]
      rfl
    rw [hmul, bochnerCLM_ccFourierC0 μ hφ hφc (mconv μ (mstar f) f) _ _]
    exact hφ.integral_mconv_mstar_mul_nonneg μ hφc hfc hfs
  · rw [← map_sub]
    refine (norm_bochnerCLM_apply_le μ hφ hφc _).trans ?_
    have h1 : ‖γ - star u * u‖ ≤ δ * (2 * ‖W‖ + 1) := by
      rw [norm_sub_rev]
      exact hclose
    have hδle : δ ≤ ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1)) := min_le_right _ _
    calc (φ 1).re * ‖γ - star u * u‖
        ≤ (φ 1).re * (δ * (2 * ‖W‖ + 1)) := mul_le_mul_of_nonneg_left h1 hCφ0
      _ ≤ ((φ 1).re + 1) * (δ * (2 * ‖W‖ + 1)) := by
          have := mul_nonneg hδpos.le hMW1.le
          nlinarith
      _ = (((φ 1).re + 1) * (2 * ‖W‖ + 1)) * δ := by ring
      _ ≤ (((φ 1).re + 1) * (2 * ‖W‖ + 1))
            * (ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1))) :=
          mul_le_mul_of_nonneg_left hδle hden.le
      _ = ε := mul_div_cancel₀ ε hden.ne'

end BochnerCLM

/-! ### The Riesz–Markov–Kakutani measure on the dual group -/

section DualMeasure

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

/-- **Continuity of the Fourier–Stieltjes transform**: for a finite inner-regular measure
`σ` on the dual group, `x ↦ ∫ χ, χ x ∂σ` is continuous on `G`.  The proof combines inner
regularity (to reduce to a compact set of characters) with the equicontinuity lemma
`IsCompact.exists_nhds_one_forall_norm_char_sub_one_le`. -/
theorem continuous_integral_char (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ]
    [σ.InnerRegularCompactLTTop] :
    Continuous fun x : G => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ := by
  have hcont : ∀ z : G, Continuous fun χ : PontryaginDual G => (χ z : ℂ) := fun z => by
    refine continuous_subtype_val.comp ?_
    change Continuous fun χ : G →ₜ* Circle => χ z
    exact continuous_eval_const z
  have hint : ∀ z : G, Integrable (fun χ : PontryaginDual G => (χ z : ℂ)) σ := fun z =>
    (integrable_const (1 : ℝ)).mono' (hcont z).aestronglyMeasurable
      (Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ z)))
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  set M : ℝ := σ.real Set.univ with hMdef
  have hM0 : 0 ≤ M := measureReal_nonneg
  -- a compact set of characters carrying most of the mass
  obtain ⟨Q, -, hQcomp, hQlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (μ := σ) (measure_ne_top σ _) (by positivity : ENNReal.ofReal (ε / 8) ≠ 0)
  have hQc : σ Qᶜ ≤ ENNReal.ofReal (ε / 8) := by
    rw [measure_compl hQcomp.measurableSet (measure_ne_top σ Q)]
    rw [tsub_le_iff_right, add_comm]
    exact hQlt.le
  have hQcreal : σ.real Qᶜ ≤ ε / 8 := ENNReal.toReal_le_of_le_ofReal (by positivity) hQc
  -- equicontinuity of `Q`
  obtain ⟨W, hW, hWsmall⟩ := hQcomp.exists_nhds_one_forall_norm_char_sub_one_le
    (ε := ε / (4 * (M + 1))) (by positivity)
  -- eventually `x * x₀⁻¹ ∈ W`
  have hnhds : {x : G | x * x₀⁻¹ ∈ W} ∈ nhds x₀ := by
    have hc : Continuous fun x : G => x * x₀⁻¹ := continuous_id.mul continuous_const
    have h1 : W ∈ nhds ((fun x : G => x * x₀⁻¹) x₀) := by
      rwa [show (fun x : G => x * x₀⁻¹) x₀ = 1 from mul_inv_cancel x₀]
    exact hc.continuousAt.preimage_mem_nhds h1
  filter_upwards [hnhds] with x hx
  rw [dist_eq_norm]
  show ‖(∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ‖ < ε
  have hsub : (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ
      = ∫ χ : PontryaginDual G, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ :=
    (integral_sub (hint x) (hint x₀)).symm
  have hsplit : ∫ χ : PontryaginDual G, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ
      = (∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ)
        + ∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ :=
    (integral_add_compl hQcomp.measurableSet ((hint x).sub (hint x₀))).symm
  -- the estimate on `Q`
  have hptQ : ∀ χ ∈ Q, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ≤ ε / (4 * (M + 1)) := by
    intro χ hχ
    have h1 : (χ x : ℂ) = (χ (x * x₀⁻¹) : ℂ) * (χ x₀ : ℂ) := by
      rw [← Circle.coe_mul, ← _root_.map_mul, inv_mul_cancel_right]
    calc ‖(χ x : ℂ) - (χ x₀ : ℂ)‖
        = ‖((χ (x * x₀⁻¹) : ℂ) - 1) * (χ x₀ : ℂ)‖ := by
          rw [h1, sub_mul, one_mul]
      _ = ‖(χ (x * x₀⁻¹) : ℂ) - 1‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
      _ ≤ ε / (4 * (M + 1)) := hWsmall χ hχ _ hx
  have hQbound : ‖∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ ≤ ε / (4 * (M + 1)) * σ.real Q :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top σ Q) hptQ
  -- the estimate on `Qᶜ`
  have hptQc : ∀ χ ∈ Qᶜ, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ≤ 2 := by
    intro χ _
    calc ‖(χ x : ℂ) - (χ x₀ : ℂ)‖
        ≤ ‖(χ x : ℂ)‖ + ‖(χ x₀ : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Circle.norm_coe, Circle.norm_coe]; norm_num
  have hQcbound : ‖∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ ≤ 2 * σ.real Qᶜ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top σ Qᶜ) hptQc
  -- assemble
  have hQreal : σ.real Q ≤ M := measureReal_mono (Set.subset_univ Q) (measure_ne_top σ _)
  have hfrac : ε / (4 * (M + 1)) * σ.real Q ≤ ε / 4 := by
    have h1 : ε / (4 * (M + 1)) * σ.real Q ≤ ε / (4 * (M + 1)) * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ε / (4 * (M + 1)) * σ.real Q
        ≤ ε / (4 * (M + 1)) * (M + 1) := h1
      _ = ε / 4 := by field_simp
  calc ‖(∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ‖
      = ‖(∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ)
          + ∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ := by rw [hsub, hsplit]
    _ ≤ ‖∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖
          + ‖∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ := norm_add_le _ _
    _ ≤ ε / (4 * (M + 1)) * σ.real Q + 2 * σ.real Qᶜ := add_le_add hQbound hQcbound
    _ ≤ ε / 4 + 2 * (ε / 8) := by
        refine add_le_add hfrac ?_
        linarith
    _ < ε := by linarith

/-- The complexification of a real compactly supported continuous function on the dual
group, as an element of `C₀(Ĝ, ℂ)`. -/
def bochnerRealC0 (γ : C_c(PontryaginDual G, ℝ)) : C₀(PontryaginDual G, ℂ) where
  toFun := fun χ => ((γ χ : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (map_continuous γ)
  zero_at_infty' :=
    (γ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).is_zero_at_infty

@[simp]
theorem bochnerRealC0_apply (γ : C_c(PontryaginDual G, ℝ)) (χ : PontryaginDual G) :
    bochnerRealC0 γ χ = ((γ χ : ℝ) : ℂ) := rfl

theorem bochnerRealC0_add (γ δ : C_c(PontryaginDual G, ℝ)) :
    bochnerRealC0 (γ + δ) = bochnerRealC0 γ + bochnerRealC0 δ := by
  ext χ
  rw [ZeroAtInftyContinuousMap.add_apply, bochnerRealC0_apply, bochnerRealC0_apply,
    bochnerRealC0_apply, CompactlySupportedContinuousMap.add_apply]
  push_cast
  ring

theorem bochnerRealC0_smul (c : ℝ) (γ : C_c(PontryaginDual G, ℝ)) :
    bochnerRealC0 (c • γ) = (c : ℂ) • bochnerRealC0 γ := by
  ext χ
  rw [ZeroAtInftyContinuousMap.smul_apply, bochnerRealC0_apply, bochnerRealC0_apply,
    CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

/-- The positive linear functional on `C_c(Ĝ, ℝ)` given by the real part of the Bochner
functional, ready for Riesz–Markov–Kakutani. -/
def bochnerLambda : C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ where
  toFun := fun γ => (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re
  map_add' := fun γ δ => by
    rw [bochnerRealC0_add, map_add, Complex.add_re]
  map_smul' := fun c γ => by
    rw [bochnerRealC0_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul]
  monotone' := fun γ δ hγδ => by
    have hpt : ∀ χ, 0 ≤ (bochnerRealC0 δ - bochnerRealC0 γ) χ := by
      intro χ
      rw [ZeroAtInftyContinuousMap.sub_apply, bochnerRealC0_apply, bochnerRealC0_apply,
        ← Complex.ofReal_sub, Complex.zero_le_real]
      exact sub_nonneg.mpr (hγδ χ)
    have h0 := bochnerCLM_nonneg μ hφ hφc hpt
    rw [map_sub] at h0
    have h1 := (Complex.nonneg_iff.mp h0).1
    rw [Complex.sub_re] at h1
    show (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re ≤ (bochnerCLM μ hφ hφc (bochnerRealC0 δ)).re
    linarith

/-- The **Bochner measure** on the dual group: the Riesz–Markov–Kakutani measure of the
positive functional `bochnerLambda`. -/
def bochnerMeasure0 : Measure (PontryaginDual G) :=
  RealRMK.rieszMeasure (bochnerLambda μ hφ hφc)

theorem bochnerMeasure0_regular : (bochnerMeasure0 μ hφ hφc).Regular :=
  RealRMK.regular_rieszMeasure _

/-- The Bochner measure is finite, with total mass at most `(φ 1).re`. -/
theorem bochnerMeasure0_isFiniteMeasure : IsFiniteMeasure (bochnerMeasure0 μ hφ hφc) := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  haveI hreg : (bochnerMeasure0 μ hφ hφc).Regular := bochnerMeasure0_regular μ hφ hφc
  -- every compact set has measure at most `ofReal (φ 1).re`
  have key : ∀ K : Set (PontryaginDual G), IsCompact K →
      bochnerMeasure0 μ hφ hφc K ≤ ENNReal.ofReal (φ 1).re := by
    intro K hK
    obtain ⟨g, hg1, -, hgs, hg01⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
    set gc : C_c(PontryaginDual G, ℝ) := ⟨(g : C(PontryaginDual G, ℝ)), hgs⟩ with hgcdef
    have h1 : bochnerMeasure0 μ hφ hφc K ≤ ENNReal.ofReal (bochnerLambda μ hφ hφc gc) :=
      RealRMK.rieszMeasure_le_of_eq_one _ (fun χ => (hg01 χ).1) hK fun χ hχ => hg1 hχ
    have h2 : bochnerLambda μ hφ hφc gc ≤ (φ 1).re := by
      have h3 : ‖bochnerRealC0 gc‖ ≤ 1 := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun χ => ?_
        show ‖((g χ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hg01 χ).1], (hg01 χ).2⟩
      calc bochnerLambda μ hφ hφc gc
          = (bochnerCLM μ hφ hφc (bochnerRealC0 gc)).re := rfl
        _ ≤ ‖bochnerCLM μ hφ hφc (bochnerRealC0 gc)‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ (φ 1).re * ‖bochnerRealC0 gc‖ := norm_bochnerCLM_apply_le μ hφ hφc _
        _ ≤ (φ 1).re * 1 := mul_le_mul_of_nonneg_left h3 hCφ0
        _ = (φ 1).re := mul_one _
    exact h1.trans (ENNReal.ofReal_le_ofReal h2)
  -- inner regularity: the total mass is bounded by the compact bound
  have huniv : bochnerMeasure0 μ hφ hφc Set.univ ≤ ENNReal.ofReal (φ 1).re := by
    by_contra hcon
    push Not at hcon
    obtain ⟨K, -, hKcomp, hKlt⟩ := isOpen_univ.exists_lt_isCompact hcon
    exact absurd (key K hKcomp) (not_le.mpr hKlt)
  exact ⟨lt_of_le_of_lt huniv ENNReal.ofReal_lt_top⟩

/-- The Bochner functional is real on (complexified) real compactly supported functions,
and computes the `bochnerMeasure0`-integral. -/
private theorem bochnerCLM_realCc (γ : C_c(PontryaginDual G, ℝ)) :
    bochnerCLM μ hφ hφc (bochnerRealC0 γ)
      = ((∫ χ, γ χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) := by
  have hstar : star (bochnerRealC0 γ) = bochnerRealC0 γ := by
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    show star ((γ χ : ℝ) : ℂ) = ((γ χ : ℝ) : ℂ)
    rw [RCLike.star_def]
    exact Complex.conj_ofReal _
  have hconj := bochnerCLM_star μ hφ hφc (bochnerRealC0 γ)
  rw [hstar] at hconj
  have him : (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj.symm
  have hre : (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re
      = ∫ χ, γ χ ∂(bochnerMeasure0 μ hφ hφc) :=
    (RealRMK.integral_rieszMeasure (bochnerLambda μ hφ hφc) γ).symm
  refine Complex.ext ?_ ?_
  · rw [hre, Complex.ofReal_re]
  · rw [him, Complex.ofReal_im]

/-- **Integral representation of the Bochner functional**: for every `u ∈ C₀(Ĝ, ℂ)`,
`bochnerCLM u = ∫ χ, u χ ∂(bochnerMeasure0)`. -/
theorem bochnerCLM_eq_integral (u : C₀(PontryaginDual G, ℂ)) :
    bochnerCLM μ hφ hφc u = ∫ χ, u χ ∂(bochnerMeasure0 μ hφ hφc) := by
  haveI hfin : IsFiniteMeasure (bochnerMeasure0 μ hφ hφc) :=
    bochnerMeasure0_isFiniteMeasure μ hφ hφc
  -- the compactly supported elements are dense in `C₀`
  have hdense : Dense {v : C₀(PontryaginDual G, ℂ) | HasCompactSupport ⇑v} := by
    rw [Metric.dense_iff]
    intro v r hr
    obtain ⟨w, hws, hwd⟩ :=
      ZeroAtInftyContinuousMap.exists_hasCompactSupport_norm_sub_le v (half_pos hr)
    refine ⟨w, Metric.mem_ball.mpr ?_, hws⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hwd (half_lt_self hr)
  have hfun : (fun v : C₀(PontryaginDual G, ℂ) => bochnerCLM μ hφ hφc v)
      = fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂(bochnerMeasure0 μ hφ hφc) := by
    refine Continuous.ext_on hdense (bochnerCLM μ hφ hφc).continuous
      (continuous_integral_zeroAtInfty (bochnerMeasure0 μ hφ hφc)) ?_
    intro v hv
    show bochnerCLM μ hφ hφc v = ∫ χ, v χ ∂(bochnerMeasure0 μ hφ hφc)
    -- decompose `v` into real and imaginary parts
    set γre : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ => (v χ).re, Complex.continuous_re.comp (map_continuous v)⟩,
        hv.comp_left (g := Complex.re) Complex.zero_re⟩ with hγredef
    set γim : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ => (v χ).im, Complex.continuous_im.comp (map_continuous v)⟩,
        hv.comp_left (g := Complex.im) Complex.zero_im⟩ with hγimdef
    have hsplit : v = bochnerRealC0 γre + Complex.I • bochnerRealC0 γim := by
      ext χ
      rw [ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
        bochnerRealC0_apply, bochnerRealC0_apply]
      show v χ = (((v χ).re : ℝ) : ℂ) + Complex.I • (((v χ).im : ℝ) : ℂ)
      rw [smul_eq_mul, mul_comm]
      exact (Complex.re_add_im (v χ)).symm
    have hint1 : Integrable (⇑(bochnerRealC0 γre)) (bochnerMeasure0 μ hφ hφc) :=
      (bochnerRealC0 γre).integrable _
    have hint2 : Integrable (⇑(bochnerRealC0 γim)) (bochnerMeasure0 μ hφ hφc) :=
      (bochnerRealC0 γim).integrable _
    have hR : ∫ χ, (bochnerRealC0 γre + Complex.I • bochnerRealC0 γim) χ
          ∂(bochnerMeasure0 μ hφ hφc)
        = (∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc))
          + Complex.I * ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc) := by
      calc ∫ χ, (bochnerRealC0 γre + Complex.I • bochnerRealC0 γim) χ
            ∂(bochnerMeasure0 μ hφ hφc)
          = ∫ χ, (bochnerRealC0 γre χ + Complex.I * bochnerRealC0 γim χ)
              ∂(bochnerMeasure0 μ hφ hφc) := by
            refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
            rw [ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
              smul_eq_mul]
        _ = (∫ χ, bochnerRealC0 γre χ ∂(bochnerMeasure0 μ hφ hφc))
              + ∫ χ, Complex.I * bochnerRealC0 γim χ ∂(bochnerMeasure0 μ hφ hφc) :=
            integral_add hint1 (hint2.const_mul _)
        _ = (∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc))
              + Complex.I * ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc) := by
            rw [integral_const_mul]
            rfl
    rw [hsplit, map_add, map_smul, bochnerCLM_realCc μ hφ hφc γre,
      bochnerCLM_realCc μ hφ hφc γim, hR,
      show ∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc)
        = ((∫ χ, γre χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) from integral_ofReal,
      show ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc)
        = ((∫ χ, γim χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) from integral_ofReal,
      smul_eq_mul]
  exact congrFun hfun u

end DualMeasure

/-! ### Bochner's theorem -/

section MainTheorem

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]
variable {φ : G → ℂ}

include μ in
/-- **Bochner's theorem.**  Every continuous function of positive type on a locally compact
Hausdorff abelian group is the Fourier–Stieltjes transform of a finite positive regular
measure on the Pontryagin dual:

`φ x = ∫ χ, χ x ∂σ`. -/
theorem _root_.IsPositiveType.exists_bochner_measure (hφ : IsPositiveType φ) (hφc : Continuous φ) :
    ∃ σ : Measure (PontryaginDual G), IsFiniteMeasure σ ∧ σ.Regular ∧
      ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ := by
  set σ₀ : Measure (PontryaginDual G) := bochnerMeasure0 μ hφ hφc with hσ₀def
  haveI : IsFiniteMeasure σ₀ := bochnerMeasure0_isFiniteMeasure μ hφ hφc
  haveI : σ₀.Regular := bochnerMeasure0_regular μ hφ hφc
  have hψc : Continuous fun x : G => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀ :=
    continuous_integral_char σ₀
  -- key identity: testing against complex `C_c` functions
  have hkey : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      ∫ x, f x * φ x ∂μ
        = ∫ x, f x * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ := by
    intro f hfc hfs
    calc ∫ x, f x * φ x ∂μ
        = posPairing μ hφ hφc (toLpCc μ f hfc hfs) :=
          (posPairing_toLpCc μ hφ hφc f hfc hfs).symm
      _ = bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs) := by
          rw [bochnerCLM_ccFourierC0 μ hφ hφc f hfc hfs,
            posPairing_toLpCc μ hφ hφc f hfc hfs]
      _ = ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₀ := bochnerCLM_eq_integral μ hφ hφc _
      _ = ∫ χ, fourierTransform μ f χ ∂σ₀ := rfl
      _ = ∫ x, f x * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ :=
          integral_fourierTransform_cc μ σ₀ hfc hfs
  -- hence `φ = conj ∘ ψ` everywhere, by the testing lemma
  have huc : Continuous fun x : G =>
      φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) :=
    hφc.sub (Complex.continuous_conj.comp hψc)
  have hvanish := huc.eq_zero_of_forall_integral_cc_eq_zero μ ?_
  swap
  · intro f hfc hfs hf0
    have hfcℂ : Continuous fun x : G => ((f x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hfc
    have hfsℂ : HasCompactSupport fun x : G => ((f x : ℝ) : ℂ) :=
      hfs.comp_left Complex.ofReal_zero
    have h1 := hkey (fun x => ((f x : ℝ) : ℂ)) hfcℂ hfsℂ
    have hint1 : Integrable (fun x => ((f x : ℝ) : ℂ) * φ x) μ :=
      (hfcℂ.mul hφc).integrable_of_hasCompactSupport hfsℂ.mul_right
    have hint2 : Integrable (fun x => ((f x : ℝ) : ℂ)
        * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) μ :=
      (hfcℂ.mul (Complex.continuous_conj.comp hψc)).integrable_of_hasCompactSupport
        hfsℂ.mul_right
    calc ∫ x, f x • (φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) ∂μ
        = ∫ x, (((f x : ℝ) : ℂ) * φ x
            - ((f x : ℝ) : ℂ) * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show f x • (φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) = _
          rw [Complex.real_smul, mul_sub]
      _ = (∫ x, ((f x : ℝ) : ℂ) * φ x ∂μ)
            - ∫ x, ((f x : ℝ) : ℂ) * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ :=
          integral_sub hint1 hint2
      _ = 0 := by rw [h1, sub_self]
  have hrep0 : ∀ x : G, φ x = conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) := fun x =>
    sub_eq_zero.mp (hvanish x)
  -- push the measure forward by inversion of the dual group
  set e : PontryaginDual G ≃ᵐ PontryaginDual G :=
    (Homeomorph.inv (PontryaginDual G)).toMeasurableEquiv with hedef
  refine ⟨σ₀.map e, Measure.isFiniteMeasure_map σ₀ e, ?_, ?_⟩
  · -- regularity of the pushforward
    have hcoe : (⇑e : PontryaginDual G → PontryaginDual G)
        = ⇑(Homeomorph.inv (PontryaginDual G)) :=
      Homeomorph.toMeasurableEquiv_coe _
    rw [show σ₀.map ⇑e = σ₀.map ⇑(Homeomorph.inv (PontryaginDual G)) by rw [hcoe]]
    exact Measure.Regular.map (Homeomorph.inv (PontryaginDual G))
  · intro x
    rw [hrep0 x]
    calc conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)
        = ∫ χ : PontryaginDual G, conj ((χ x : Circle) : ℂ) ∂σ₀ := integral_conj.symm
      _ = ∫ χ : PontryaginDual G, ((e χ) x : ℂ) ∂σ₀ := by
          refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
          show conj ((χ x : Circle) : ℂ) = (((e χ) x : Circle) : ℂ)
          rw [← Circle.coe_inv_eq_conj]
          rfl
      _ = ∫ χ, (χ x : ℂ) ∂(σ₀.map e) :=
          (MeasureTheory.integral_map_equiv e fun χ : PontryaginDual G =>
            ((χ x : Circle) : ℂ)).symm

include μ in
/-- **Uniqueness in Bochner's theorem**: the representing measure of a function of positive
type is unique among finite regular measures.  (Immediate from the Fourier–Stieltjes
uniqueness theorem; the positivity hypothesis is kept for the sake of the API.) -/
theorem _root_.IsPositiveType.bochner_measure_unique (hφ : IsPositiveType φ)
    {σ σ' : Measure (PontryaginDual G)} [IsFiniteMeasure σ] [IsFiniteMeasure σ']
    [σ.Regular] [σ'.Regular]
    (h : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ) (h' : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ') :
    σ = σ' :=
  measure_ext_of_forall_integral_char_eq μ fun x => (h x).symm.trans (h' x)

/-- **The total mass of the Bochner measure**: under the representation of Bochner's
theorem, `φ 1` is the (real, nonnegative) total mass of `σ`. -/
theorem _root_.IsPositiveType.bochner_measure_mass (hφ : IsPositiveType φ)
    {σ : Measure (PontryaginDual G)} [IsFiniteMeasure σ]
    (h : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ) :
    φ 1 = ((σ.real Set.univ : ℝ) : ℂ) := by
  rw [h 1]
  calc ∫ χ : PontryaginDual G, ((χ (1 : G) : Circle) : ℂ) ∂σ
      = ∫ _χ : PontryaginDual G, (1 : ℂ) ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show ((χ (1 : G) : Circle) : ℂ) = 1
        rw [_root_.map_one, Circle.coe_one]
    _ = ((σ.real Set.univ : ℝ) : ℂ) := by
        rw [integral_const, Complex.real_smul, mul_one]

end MainTheorem

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# The dual Haar measure and Fourier inversion for positive-type functions

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
constructs a **Haar measure on the Pontryagin dual** `Ĝ = PontryaginDual G` and proves the
**Fourier inversion formula** for continuous integrable functions of positive type.

Everything is phrased with positive measures only: complex measures are never used; the
blueprint's "inverse Fourier transforms of measures" are systematically replaced by integrals
of bounded continuous densities against finite positive (Bochner) measures.

## Overview of the construction

* For a normalized bump `h` on `G`, the convolution square `e = hℂ ⋆ (hℂ)^*` is a continuous
  compactly supported function of positive type whose Fourier transform is
  `‖𝓕hℂ‖² ≥ 0` (`fourierTransform_mconv_mstar`); by
  `exists_nhds_forall_bump_fourierTransform_close`, for every compact `K ⊆ Ĝ` the bump can be
  chosen so that `𝓕e ≥ 1/4` on `K`.  The bundle (square, Bochner measure, lower bound) is the
  structure `AdmissibleSquare μ K`, produced by `exists_admissibleSquare`.
* `integral_char_mul_fourierTransform` (the *inverse-transform bridge*): for a finite inner
  regular `σ` on `Ĝ` and integrable `f`,
  `∫ χ, χ(x) ⬝ 𝓕f(χ) ∂σ = (f ⋆ φ_σ) x` where `φ_σ(y) = ∫ χ, χ(y) ∂σ`.
* `integral_c0_mul_eq_of_forall_integral_char_mul_eq` (*density-form uniqueness*) and
  `integral_c0_mul_fourierTransform_symm` (*symmetric identity*):
  `∫ a ⬝ 𝓕f ∂σₑ = ∫ a ⬝ 𝓕e ∂σ_f` for all `a ∈ C₀(Ĝ, ℂ)`.
* The **dual Haar functional** `dualLambda μ : C_c(Ĝ, ℝ) →ₚ[ℝ] ℝ`,
  `Λ γ = ∫ χ, γ(χ) / (𝓕e χ).re ∂σₑ` for any admissible square `e` for `tsupport γ`
  (well-defined by `AdmissibleSquare.pairing_congr`), and the **dual Haar measure**
  `dualHaar μ` obtained from it by Riesz–Markov–Kakutani.  It is regular, translation
  invariant (via the modulation action on admissible squares, `AdmissibleSquare.mulChar`),
  nonzero and hence a Haar measure: instances `(dualHaar μ).Regular` and
  `(dualHaar μ).IsHaarMeasure`.
* The **density identity** `integral_cc_mul_fourierTransform_dualHaar`:
  `∫ a ⬝ 𝓕f ∂(dualHaar μ) = ∫ a ∂σ_f` for `a ∈ C_c(Ĝ, ℂ)` and `f` continuous integrable with
  Bochner measure `σ_f`; extended to bounded continuous integrands in
  `integral_bddContinuous_mul_fourierTransform_dualHaar`.
* Consequences: `𝓕f` is real and nonnegative (`IsPositiveType.fourierTransform_im`,
  `fourierTransform_re_nonneg`), integrable against `dualHaar μ`
  (`integrable_fourierTransform_dualHaar`) with total integral the mass of `σ_f`
  (`integral_fourierTransform_dualHaar`), and finally

## Main results

* `IsPositiveType.fourier_inversion` : **Fourier inversion**: for `f` continuous integrable
  of positive type, `f x = ∫ χ, χ(x) ⬝ 𝓕f(χ) ∂(dualHaar μ)`;
* `dualHaar μ` with instances `Regular`, `IsHaarMeasure`;
* `exists_positiveType_cc_eq_one`: normalized positive-type `C_c` functions supported near
  `1`, for the duality layer.
-/


open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported
  Pointwise

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used pervasively to beta-reduce integrands and to unfold definitional equalities.

namespace MeasureTheory

/-! ### Quotients by a function without zeros on the support of the numerator -/

section QuotientContinuity

variable {X : Type*} [TopologicalSpace X] {𝕜 : Type*} [NormedField 𝕜]

/-- If `u` has no zeros on `tsupport γ`, the (junk-value) quotient `γ / u` is continuous:
away from `tsupport γ` it vanishes identically, and on a neighborhood of `tsupport γ` the
denominator does not vanish. -/
theorem _root_.Continuous.div_of_tsupport_ne_zero {γ u : X → 𝕜} (hγ : Continuous γ)
    (hu : Continuous u) (h : ∀ x ∈ tsupport γ, u x ≠ 0) :
    Continuous fun x => γ x / u x := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx : u x₀ = 0
  · have hx₀ : x₀ ∉ tsupport γ := fun hmem => h x₀ hmem hx
    have hev : (fun x => γ x / u x) =ᶠ[nhds x₀] fun _ => (0 : 𝕜) := by
      filter_upwards [(isClosed_tsupport γ).isOpen_compl.mem_nhds hx₀] with x hxmem
      rw [image_eq_zero_of_notMem_tsupport hxmem, zero_div]
    exact ContinuousAt.congr continuousAt_const hev.symm
  · exact hγ.continuousAt.div hu.continuousAt hx

end QuotientContinuity

/-! ### One-sided testing against nonnegative `C_c` functions -/

section Testing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **One-sided testing lemma**: on a locally compact Hausdorff space with an open-positive
measure that is finite on compacts, a continuous real function whose integral against every
nonnegative `C_c` test function is nonnegative is itself nonnegative. -/
theorem _root_.Continuous.nonneg_of_forall_integral_cc_nonneg {u : X → ℝ} (hu : Continuous u)
    (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ g : X → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      0 ≤ ∫ x, g x * u x ∂ν) :
    ∀ x, 0 ≤ u x := by
  intro x₀
  by_contra hneg
  push Not at hneg
  -- a neighborhood of `x₀` on which `u < u x₀ / 2 < 0`
  have hVnhds : {x : X | u x < u x₀ / 2} ∈ nhds x₀ := by
    have hc : Continuous fun x => u x := hu
    have h0 : Set.Iio (u x₀ / 2) ∈ nhds (u x₀) := Iio_mem_nhds (by linarith)
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨V, hVsub, hVopen, hVx₀⟩ := mem_nhds_iff.mp hVnhds
  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hVx₀)
  obtain ⟨g, hg1, hg0, hgs, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have hgnonneg : ∀ x, 0 ≤ g x := fun x => (hg01 x).1
  have hgsupp : tsupport ⇑g ⊆ {x : X | u x < u x₀ / 2} := by
    have h1 : support ⇑g ⊆ interior L := fun x hx => by
      by_contra hxL
      exact hx (hg0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVsub)
  have hgint : Integrable (⇑g) ν := g.continuous.integrable_of_hasCompactSupport hgs
  have hgpos : 0 < ∫ x, g x ∂ν :=
    integral_pos_of_integrable_nonneg_nonzero (x := x₀) g.continuous hgint
      (fun x => (hg01 x).1) (by rw [hg1 rfl]; exact one_ne_zero)
  -- the tested integral is at most `(u x₀ / 2) ⬝ ∫ g < 0`
  have hint : Integrable (fun x => g x * u x) ν :=
    (g.continuous.mul hu).integrable_of_hasCompactSupport hgs.mul_right
  have hbound : ∫ x, g x * u x ∂ν ≤ ∫ x, g x * (u x₀ / 2) ∂ν := by
    refine integral_mono hint (hgint.mul_const _) fun x => ?_
    by_cases hx : x ∈ tsupport ⇑g
    · exact mul_le_mul_of_nonneg_left (hgsupp hx).le (hgnonneg x)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hlt : ∫ x, g x * (u x₀ / 2) ∂ν < 0 := by
    rw [integral_mul_const]
    exact mul_neg_of_pos_of_neg hgpos (by linarith)
  have h0 := h ⇑g g.continuous hgs hgnonneg
  linarith

end Testing

/-! ### Character helpers -/

section CharHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

theorem _root_.PontryaginDual.continuous_char_apply (x : G) :
    Continuous fun χ : PontryaginDual G => ((χ x : Circle) : ℂ) := by
  refine continuous_subtype_val.comp ?_
  change Continuous fun χ : G →ₜ* Circle => χ x
  exact continuous_eval_const x

/-- Conjugating a character value inverts the argument. -/
theorem _root_.PontryaginDual.conj_char_apply (χ : PontryaginDual G) (y : G) :
    conj ((χ y : Circle) : ℂ) = ((χ y⁻¹ : Circle) : ℂ) := by
  rw [map_inv, Circle.coe_inv_eq_conj]

/-- The multiplicativity of characters, in the form used by the Fubini computations. -/
theorem _root_.PontryaginDual.char_mul_conj_char (χ : PontryaginDual G) (x y : G) :
    ((χ x : Circle) : ℂ) * conj ((χ y : Circle) : ℂ) = ((χ (y⁻¹ * x) : Circle) : ℂ) := by
  rw [conj_char_apply, ← Circle.coe_mul, ← _root_.map_mul, mul_comm x y⁻¹]

variable {mΓ : MeasurableSpace (PontryaginDual G)} [OpensMeasurableSpace (PontryaginDual G)]

theorem _root_.PontryaginDual.integrable_char (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] (x : G) :
    Integrable (fun χ : PontryaginDual G => ((χ x : Circle) : ℂ)) σ :=
  (integrable_const (1 : ℝ)).mono' (continuous_char_apply x).aestronglyMeasurable
    (Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ x)))

theorem _root_.PontryaginDual.norm_integral_char_le (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] (x : G) :
    ‖∫ χ : PontryaginDual G, ((χ x : Circle) : ℂ) ∂σ‖ ≤ σ.real Set.univ := by
  calc ‖∫ χ : PontryaginDual G, ((χ x : Circle) : ℂ) ∂σ‖
      ≤ ∫ _χ : PontryaginDual G, (1 : ℝ) ∂σ :=
        norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ x)))
    _ = σ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]

end CharHelpers

/-! ### The inverse-transform bridge -/

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section Bridge

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

/-- Joint continuity of character evaluation, in the form used by the Fubini kernels. -/
private theorem continuous_char_eval :
    Continuous fun p : PontryaginDual G × G => ((p.1 p.2 : Circle) : ℂ) := by
  change Continuous fun p : (G →ₜ* Circle) × G => ((p.1 p.2 : Circle) : ℂ)
  exact continuous_induced_dom.comp continuous_eval

/-- The inverse-transform bridge for continuous compactly supported functions:
`∫ χ, χ(x) ⬝ 𝓕g(χ) ∂σ = (g ⋆ φ_σ)(x)` where `φ_σ(y) = ∫ χ, χ(y) ∂σ`. -/
private theorem integral_char_mul_fourierTransform_cc
    (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop]
    {g : G → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g) (x : G) :
    ∫ χ, (χ x : ℂ) * fourierTransform μ g χ ∂σ
      = mconv μ g (fun y => ∫ χ, (χ y : ℂ) ∂σ) x := by
  obtain ⟨C, hC⟩ := hgc.bounded_above_of_compact_support hgs
  have hFc : Continuous (uncurry fun (χ : PontryaginDual G) (y : G) =>
      (χ x : ℂ) * (g y * conj (χ y : ℂ))) :=
    (((continuous_char_apply x).comp continuous_fst)).mul
      ((hgc.comp continuous_snd).mul (Complex.continuous_conj.comp continuous_char_eval))
  have hFb : ∀ (χ : PontryaginDual G) (y : G),
      ‖(χ x : ℂ) * (g y * conj (χ y : ℂ))‖ ≤ C := by
    intro χ y
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe,
      mul_one]
    exact hC y
  have hFsupp : ∀ (χ : PontryaginDual G) (y : G), y ∉ tsupport g →
      (χ x : ℂ) * (g y * conj (χ y : ℂ)) = 0 := fun χ y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  calc ∫ χ, (χ x : ℂ) * fourierTransform μ g χ ∂σ
      = ∫ χ, ∫ y, (χ x : ℂ) * (g y * conj (χ y : ℂ)) ∂μ ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show (χ x : ℂ) * fourierTransform μ g χ = _
        rw [fourierTransform_apply, ← integral_const_mul]
    _ = ∫ y, ∫ χ, (χ x : ℂ) * (g y * conj (χ y : ℂ)) ∂σ ∂μ :=
        integral_integral_swap_of_finite_of_compactSupport hFc hFb hgs hFsupp
    _ = mconv μ g (fun y => ∫ χ, (χ y : ℂ) ∂σ) x := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show ∫ χ, (χ x : ℂ) * (g y * conj (χ y : ℂ)) ∂σ
          = g y * ∫ χ, (χ (y⁻¹ * x) : ℂ) ∂σ
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show (χ x : ℂ) * (g y * conj (χ y : ℂ)) = g y * (χ (y⁻¹ * x) : ℂ)
        rw [← char_mul_conj_char χ x y]
        ring

/-- **The inverse-transform bridge.**  For a finite inner regular measure `σ` on the dual
group and an integrable `f : G → ℂ`,

`∫ χ, χ(x) ⬝ 𝓕f(χ) ∂σ = (f ⋆ φ_σ)(x)`,   where `φ_σ(y) = ∫ χ, χ(y) ∂σ`.

For `f` continuous compactly supported this is a direct Fubini computation; the general case
follows by `L¹`-approximation. -/
theorem integral_char_mul_fourierTransform
    (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop]
    {f : G → ℂ} (hfi : Integrable f μ) (x : G) :
    ∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ
      = mconv μ f (fun y => ∫ χ, (χ y : ℂ) ∂σ) x := by
  set φσ : G → ℂ := fun y => ∫ χ, (χ y : ℂ) ∂σ with hφσdef
  have hφσc : Continuous φσ := continuous_integral_char σ
  set M : ℝ := σ.real Set.univ with hMdef
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hφσb : ∀ y, ‖φσ y‖ ≤ M := fun y => norm_integral_char_le σ y
  have hshiftm : AEStronglyMeasurable (fun y => φσ (y⁻¹ * x)) μ :=
    (hφσc.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable
  have hIchar : ∀ {u : G → ℂ}, Integrable u μ →
      Integrable (fun χ => (χ x : ℂ) * fourierTransform μ u χ) σ := by
    intro u hui
    refine (integrable_const (∫ z, ‖u z‖ ∂μ)).mono'
      (((continuous_char_apply x).mul
        (continuous_fourierTransform μ hui)).aestronglyMeasurable)
      (Eventually.of_forall fun χ => ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact norm_fourierTransform_le μ u χ
  have key : ∀ δ : ℝ, 0 < δ →
      ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ) - mconv μ f φσ x‖ ≤ δ * (2 * M) := by
    intro δ hδ
    obtain ⟨v, hvc, hvs, hvi, hvclose⟩ := exists_hasCompactSupport_integral_norm_sub_le hfi hδ
    have hbase := integral_char_mul_fourierTransform_cc μ σ hvc hvs x
    -- the σ-side error
    have h1 : ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ)
        - ∫ χ, (χ x : ℂ) * fourierTransform μ v χ ∂σ‖ ≤ δ * M := by
      rw [← integral_sub (hIchar hfi) (hIchar hvi)]
      calc ‖∫ χ, ((χ x : ℂ) * fourierTransform μ f χ
              - (χ x : ℂ) * fourierTransform μ v χ) ∂σ‖
          ≤ ∫ _χ, δ ∂σ := by
            refine norm_integral_le_of_norm_le (integrable_const _)
              (Eventually.of_forall fun χ => ?_)
            rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
            exact (norm_fourierTransform_sub_le μ hfi hvi χ).trans hvclose
        _ = δ * M := by rw [integral_const, smul_eq_mul, mul_comm]
    -- the convolution-side error
    have hIf : Integrable (fun y => f y * φσ (y⁻¹ * x)) μ :=
      hfi.mul_bdd hshiftm (Eventually.of_forall fun y => hφσb _)
    have hIv : Integrable (fun y => v y * φσ (y⁻¹ * x)) μ :=
      hvi.mul_bdd hshiftm (Eventually.of_forall fun y => hφσb _)
    have h2 : ‖mconv μ v φσ x - mconv μ f φσ x‖ ≤ δ * M := by
      have hsub : mconv μ v φσ x - mconv μ f φσ x
          = ∫ y, (v y - f y) * φσ (y⁻¹ * x) ∂μ := by
        rw [mconv_apply, mconv_apply, ← integral_sub hIv hIf]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        ring
      rw [hsub]
      calc ‖∫ y, (v y - f y) * φσ (y⁻¹ * x) ∂μ‖
          ≤ ∫ y, ‖v y - f y‖ * M ∂μ := by
            refine norm_integral_le_of_norm_le ((hvi.sub hfi).norm.mul_const M)
              (Eventually.of_forall fun y => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hφσb _) (norm_nonneg _)
        _ = (∫ y, ‖v y - f y‖ ∂μ) * M := integral_mul_const _ _
        _ ≤ δ * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            calc ∫ y, ‖v y - f y‖ ∂μ
                = ∫ y, ‖f y - v y‖ ∂μ :=
                  integral_congr_ae (Eventually.of_forall fun y => norm_sub_rev _ _)
              _ ≤ δ := hvclose
    calc ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ) - mconv μ f φσ x‖
        = ‖((∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ)
              - ∫ χ, (χ x : ℂ) * fourierTransform μ v χ ∂σ)
            + (mconv μ v φσ x - mconv μ f φσ x)‖ := by
          rw [← hbase]
          congr 1
          ring
      _ ≤ ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ)
              - ∫ χ, (χ x : ℂ) * fourierTransform μ v χ ∂σ‖
            + ‖mconv μ v φσ x - mconv μ f φσ x‖ := norm_add_le _ _
      _ ≤ δ * M + δ * M := add_le_add h1 h2
      _ = δ * (2 * M) := by ring
  have h0 : ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ) - mconv μ f φσ x‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (2 * M + 1) := by positivity
    refine (key _ hδ).trans ?_
    have h3 : ε / (2 * M + 1) * (2 * M) ≤ ε / (2 * M + 1) * (2 * M + 1) := by
      refine mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [div_mul_cancel₀ ε (by positivity : (2 * M + 1 : ℝ) ≠ 0)] at h3
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end Bridge

/-! ### Density-form uniqueness and the symmetric identity -/

section DensityUniqueness

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

/-- Integration of `C₀` functions against a bounded continuous density and a finite measure
is a continuous functional on `C₀`. -/
private theorem continuous_integral_c0_mul (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] {u : PontryaginDual G → ℂ} (huc : Continuous u) {C : ℝ}
    (hub : ∀ χ, ‖u χ‖ ≤ C) :
    Continuous fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u χ ∂σ := by
  set C' : ℝ := max C 0 with hC'def
  have hub' : ∀ χ, ‖u χ‖ ≤ C' := fun χ => (hub χ).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hint : ∀ a : C₀(PontryaginDual G, ℂ), Integrable (fun χ => a χ * u χ) σ := fun a =>
    (integrable_const (‖a‖ * C')).mono' ((map_continuous a).mul huc).aestronglyMeasurable
      (Eventually.of_forall fun χ => by
        rw [norm_mul]
        exact mul_le_mul (a.norm_apply_le χ) (hub' χ) (norm_nonneg _) (norm_nonneg a))
  refine (LipschitzWith.of_dist_le_mul
    (K := (C' * σ.real Set.univ).toNNReal) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (∫ χ, a χ * u χ ∂σ) - ∫ χ, b χ * u χ ∂σ = ∫ χ, (a - b) χ * u χ ∂σ := by
    rw [← integral_sub (hint a) (hint b)]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show a χ * u χ - b χ * u χ = (a - b) χ * u χ
    rw [ZeroAtInftyContinuousMap.sub_apply]
    ring
  rw [hsub]
  calc ‖∫ χ, (a - b) χ * u χ ∂σ‖
      ≤ ∫ _χ, ‖a - b‖ * C' ∂σ := by
        refine norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun χ => ?_)
        rw [norm_mul]
        exact mul_le_mul ((a - b).norm_apply_le χ) (hub' χ) (norm_nonneg _) (norm_nonneg _)
    _ = C' * σ.real Set.univ * ‖a - b‖ := by
        rw [integral_const, smul_eq_mul]
        ring
    _ ≤ ((C' * σ.real Set.univ).toNNReal : ℝ) * ‖a - b‖ :=
        mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

/-- Fubini for a `C_c` transform against a bounded continuous density: the inner integral
localizes the hypothesis of `integral_c0_mul_eq_of_forall_integral_char_mul_eq`. -/
private theorem integral_fourier_mul_density (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop]
    {u : PontryaginDual G → ℂ} (huc : Continuous u) {C : ℝ} (hub : ∀ χ, ‖u χ‖ ≤ C)
    {g : G → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∫ χ, fourierTransform μ g χ * u χ ∂σ
      = ∫ y, g y * ∫ χ, (χ y⁻¹ : ℂ) * u χ ∂σ ∂μ := by
  obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support hgs
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (u 1)) (hub 1)
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg (g 1)) (hCg 1)
  have hFc : Continuous (uncurry fun (χ : PontryaginDual G) (y : G) =>
      g y * conj (χ y : ℂ) * u χ) :=
    ((hgc.comp continuous_snd).mul
      (Complex.continuous_conj.comp continuous_char_eval)).mul (huc.comp continuous_fst)
  have hFb : ∀ (χ : PontryaginDual G) (y : G), ‖g y * conj (χ y : ℂ) * u χ‖ ≤ Cg * C := by
    intro χ y
    rw [norm_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact mul_le_mul (hCg y) (hub χ) (norm_nonneg _) hCg0
  have hFsupp : ∀ (χ : PontryaginDual G) (y : G), y ∉ tsupport g →
      g y * conj (χ y : ℂ) * u χ = 0 := fun χ y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  calc ∫ χ, fourierTransform μ g χ * u χ ∂σ
      = ∫ χ, ∫ y, g y * conj (χ y : ℂ) * u χ ∂μ ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show fourierTransform μ g χ * u χ = _
        rw [fourierTransform_apply, ← integral_mul_const]
    _ = ∫ y, ∫ χ, g y * conj (χ y : ℂ) * u χ ∂σ ∂μ :=
        integral_integral_swap_of_finite_of_compactSupport hFc hFb hgs hFsupp
    _ = ∫ y, g y * ∫ χ, (χ y⁻¹ : ℂ) * u χ ∂σ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show ∫ χ, g y * conj (χ y : ℂ) * u χ ∂σ = g y * ∫ χ, (χ y⁻¹ : ℂ) * u χ ∂σ
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show g y * conj (χ y : ℂ) * u χ = g y * ((χ y⁻¹ : ℂ) * u χ)
        rw [← conj_char_apply]
        ring

include μ in
/-- **Density-form uniqueness.**  If two bounded continuous densities against two finite
inner regular measures on the dual have the same "inverse transforms"
`∫ χ, χ(x) ⬝ uᵢ(χ) ∂σᵢ` for every `x : G`, then they integrate all of `C₀(Ĝ, ℂ)` equally. -/
theorem integral_c0_mul_eq_of_forall_integral_char_mul_eq
    {σ₁ σ₂ : Measure (PontryaginDual G)} [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [σ₁.InnerRegularCompactLTTop] [σ₂.InnerRegularCompactLTTop]
    {u₁ u₂ : PontryaginDual G → ℂ} (hu₁c : Continuous u₁) (hu₂c : Continuous u₂)
    {C₁ C₂ : ℝ} (hu₁b : ∀ χ, ‖u₁ χ‖ ≤ C₁) (hu₂b : ∀ χ, ‖u₂ χ‖ ≤ C₂)
    (h : ∀ x : G, ∫ χ, (χ x : ℂ) * u₁ χ ∂σ₁ = ∫ χ, (χ x : ℂ) * u₂ χ ∂σ₂)
    (a : C₀(PontryaginDual G, ℂ)) :
    ∫ χ, a χ * u₁ χ ∂σ₁ = ∫ χ, a χ * u₂ χ ∂σ₂ := by
  have hEqOn : Set.EqOn (fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₁ χ ∂σ₁)
      (fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₂ χ ∂σ₂)
      (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
    rintro _ ⟨g, hgc, hgs, rfl⟩
    show ∫ χ, fourierTransform μ g χ * u₁ χ ∂σ₁ = ∫ χ, fourierTransform μ g χ * u₂ χ ∂σ₂
    rw [integral_fourier_mul_density μ σ₁ hu₁c hu₁b hgc hgs,
      integral_fourier_mul_density μ σ₂ hu₂c hu₂b hgc hgs]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show g y * ∫ χ, (χ y⁻¹ : ℂ) * u₁ χ ∂σ₁ = g y * ∫ χ, (χ y⁻¹ : ℂ) * u₂ χ ∂σ₂
    rw [h y⁻¹]
  have hfun : (fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₁ χ ∂σ₁)
      = fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₂ χ ∂σ₂ :=
    Continuous.ext_on (dense_ccFourierSubalgebra μ)
      (continuous_integral_c0_mul σ₁ hu₁c hu₁b)
      (continuous_integral_c0_mul σ₂ hu₂c hu₂b) hEqOn
  exact congrFun hfun a

/-- **The symmetric identity.**  For `e` continuous compactly supported with Bochner measure
`σₑ` and `f` integrable with Bochner measure `σ_f`,

`∫ χ, a(χ) ⬝ 𝓕f(χ) ∂σₑ = ∫ χ, a(χ) ⬝ 𝓕e(χ) ∂σ_f`   for every `a ∈ C₀(Ĝ, ℂ)`. -/
theorem integral_c0_mul_fourierTransform_symm
    {e : G → ℂ} (hec : Continuous e) (hes : HasCompactSupport e)
    (σe : Measure (PontryaginDual G)) [IsFiniteMeasure σe] [σe.InnerRegularCompactLTTop]
    (hrepe : ∀ x : G, e x = ∫ χ, (χ x : ℂ) ∂σe)
    {f : G → ℂ} (hfi : Integrable f μ)
    (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf] [σf.InnerRegularCompactLTTop]
    (hrepf : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    (a : C₀(PontryaginDual G, ℂ)) :
    ∫ χ, a χ * fourierTransform μ f χ ∂σe = ∫ χ, a χ * fourierTransform μ e χ ∂σf := by
  have hei : Integrable e μ := hec.integrable_of_hasCompactSupport hes
  refine integral_c0_mul_eq_of_forall_integral_char_mul_eq μ
    (continuous_fourierTransform μ hfi) (continuous_fourierTransform μ hei)
    (fun χ => norm_fourierTransform_le μ f χ) (fun χ => norm_fourierTransform_le μ e χ)
    (fun x => ?_) a
  rw [integral_char_mul_fourierTransform μ σe hfi x,
    integral_char_mul_fourierTransform μ σf hei x,
    show (fun y => ∫ χ, (χ y : ℂ) ∂σe) = e from funext fun y => (hrepe y).symm,
    show (fun y => ∫ χ, (χ y : ℂ) ∂σf) = f from funext fun y => (hrepf y).symm,
    mconv_comm μ f e]

end DensityUniqueness

/-! ### Transforms of convolution squares -/

section ConvolutionSquare

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

/-- The Fourier transform of a convolution square is the (real, nonnegative) squared modulus
of the transform: `𝓕(g ⋆ g^*) = ‖𝓕g‖²`. -/
theorem _root_.PontryaginDual.fourierTransform_mconv_mstar {g : G → ℂ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) (χ : PontryaginDual G) :
    fourierTransform μ (mconv μ g (mstar g)) χ
      = ((‖fourierTransform μ g χ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourierTransform_mconv μ hgc hgs hgc.mstar hgs.mstar χ, fourierTransform_mstar μ g χ,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

end ConvolutionSquare

/-! ### Admissible squares -/

section AdmissibleSquares

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- An **admissible square for a compact set `K` of characters**: a continuous compactly
supported function `e` on `G` (in practice a convolution square of a bump) whose Fourier
transform is real, nonnegative, and at least `1/4` on `K`, together with its Bochner measure
`σ` (finite, regular, nonzero, representing `e`).  This is the data from which the dual Haar
functional is built. -/
structure AdmissibleSquare (K : Set (PontryaginDual G)) where
  /-- The convolution square on the group. -/
  e : G → ℂ
  cont : Continuous e
  supp : HasCompactSupport e
  transform_im : ∀ χ, (fourierTransform μ e χ).im = 0
  transform_nonneg : ∀ χ, 0 ≤ (fourierTransform μ e χ).re
  lower : ∀ χ ∈ K, (4 : ℝ)⁻¹ ≤ (fourierTransform μ e χ).re
  /-- The Bochner measure of `e`. -/
  σ : Measure (PontryaginDual G)
  finite : IsFiniteMeasure σ
  regular : σ.Regular
  ne_zero : σ ≠ 0
  rep : ∀ x : G, e x = ∫ χ, (χ x : ℂ) ∂σ

namespace AdmissibleSquare

variable {K K' : Set (PontryaginDual G)}

theorem integrable (E : AdmissibleSquare μ K) : Integrable E.e μ :=
  E.cont.integrable_of_hasCompactSupport E.supp

theorem continuous_transform (E : AdmissibleSquare μ K) :
    Continuous (fourierTransform μ E.e) :=
  continuous_fourierTransform μ (E.integrable μ)

/-- The transform of an admissible square is (the coercion of) its real part. -/
theorem transform_eq (E : AdmissibleSquare μ K) (χ : PontryaginDual G) :
    fourierTransform μ E.e χ = (((fourierTransform μ E.e χ).re : ℝ) : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, E.transform_im χ])

theorem transform_ne_zero (E : AdmissibleSquare μ K) {χ : PontryaginDual G} (hχ : χ ∈ K) :
    fourierTransform μ E.e χ ≠ 0 := by
  intro h0
  have h := E.lower χ hχ
  rw [h0, Complex.zero_re] at h
  norm_num at h

theorem re_transform_ne_zero (E : AdmissibleSquare μ K) {χ : PontryaginDual G}
    (hχ : χ ∈ K) : (fourierTransform μ E.e χ).re ≠ 0 := by
  have h := E.lower χ hχ
  intro h0
  rw [h0] at h
  norm_num at h

end AdmissibleSquare

/-- **Existence of admissible squares**: for every compact `K ⊆ Ĝ` there is an admissible
square, obtained as the convolution square of a normalized bump supported close enough
to `1` (via `exists_nhds_forall_bump_fourierTransform_close`). -/
theorem exists_admissibleSquare {K : Set (PontryaginDual G)} (hK : IsCompact K) :
    Nonempty (AdmissibleSquare μ K) := by
  obtain ⟨U, hU, hUprop⟩ :=
    exists_nhds_forall_bump_fourierTransform_close μ hK (ε := 2⁻¹) (by norm_num)
  obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ U hU
  set hC : G → ℂ := fun x => ((h x : ℝ) : ℂ) with hhCdef
  have hhCc : Continuous hC := Complex.continuous_ofReal.comp hhc
  have hhCs : HasCompactSupport hC := hhs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hec : Continuous (mconv μ hC (mstar hC)) := hhCc.mconv μ hhCs hhCc.mstar hhCs.mstar
  have hes : HasCompactSupport (mconv μ hC (mstar hC)) := hhCs.mconv μ hhCs.mstar
  have hpt : IsPositiveType (mconv μ hC (mstar hC)) := isPositiveType_mconv_mstar μ hhCc hhCs
  have htrans : ∀ χ, fourierTransform μ (mconv μ hC (mstar hC)) χ
      = ((‖fourierTransform μ hC χ‖ ^ 2 : ℝ) : ℂ) := fun χ =>
    fourierTransform_mconv_mstar μ hhCc hhCs χ
  obtain ⟨σ, hfin, hreg, hrep⟩ := hpt.exists_bochner_measure μ hec
  haveI := hfin
  -- the lower bound on `K`
  have hlow : ∀ χ ∈ K, (4 : ℝ)⁻¹ ≤ (fourierTransform μ (mconv μ hC (mstar hC)) χ).re := by
    intro χ hχ
    have hclose := hUprop h hhc hhs hh0 hhsupp hhint χ hχ
    have hge : (2 : ℝ)⁻¹ ≤ ‖fourierTransform μ hC χ‖ := by
      have h1 : (1 : ℝ) - ‖fourierTransform μ hC χ‖ ≤ 2⁻¹ := by
        calc (1 : ℝ) - ‖fourierTransform μ hC χ‖
            = ‖(1 : ℂ)‖ - ‖fourierTransform μ hC χ‖ := by rw [norm_one]
          _ ≤ ‖(1 : ℂ) - fourierTransform μ hC χ‖ := norm_sub_norm_le _ _
          _ = ‖fourierTransform μ hC χ - 1‖ := norm_sub_rev _ _
          _ ≤ 2⁻¹ := hclose
      linarith
    rw [htrans χ, Complex.ofReal_re]
    calc (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 := by norm_num
      _ ≤ ‖fourierTransform μ hC χ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
  -- positivity of the mass
  have hr : 0 < ∫ y, ‖hC y‖ ^ 2 ∂μ := by
    have hsqeq : (fun y => ‖hC y‖ ^ 2) = fun y => h y ^ 2 := funext fun y => by
      show ‖((h y : ℝ) : ℂ)‖ ^ 2 = h y ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsqeq]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, h x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [show h = fun _ => (0 : ℝ) from funext hcon] at hhint
      simp at hhint
    have hsqc : Continuous fun y => h y ^ 2 := by fun_prop
    have hsqs : HasCompactSupport fun y => h y ^ 2 := by
      refine hhs.mono fun y hy => ?_
      simp only [mem_support] at hy ⊢
      exact fun h0 => hy (by rw [h0]; ring)
    exact integral_pos_of_integrable_nonneg_nonzero (x := x₀) hsqc
      (hsqc.integrable_of_hasCompactSupport hsqs) (fun y => sq_nonneg _)
      (pow_ne_zero 2 hx₀)
  refine ⟨⟨mconv μ hC (mstar hC), hec, hes,
    (fun χ => by rw [htrans χ]; exact Complex.ofReal_im _),
    (fun χ => by rw [htrans χ, Complex.ofReal_re]; exact sq_nonneg _),
    hlow, σ, hfin, hreg, ?_, hrep⟩⟩
  -- `σ ≠ 0` because the total mass is `e 1 = ∫ ‖hC‖² > 0`
  intro h0
  have hmass := hpt.bochner_measure_mass hrep
  rw [mconv_mstar_self_one μ hC, h0] at hmass
  have : (∫ y, ‖hC y‖ ^ 2 ∂μ) = (0 : Measure (PontryaginDual G)).real Set.univ := by
    exact_mod_cast hmass
  rw [show (0 : Measure (PontryaginDual G)).real Set.univ = 0 by
    simp [measureReal_def]] at this
  exact hr.ne' this

/-! ### Modulation of admissible squares -/

namespace AdmissibleSquare

variable {K : Set (PontryaginDual G)}

/-- **Modulation**: multiplying an admissible square by a character `η` produces an
admissible square for the translated compact set `η ⬝ K`, whose Bochner measure is the
pushforward of the original one under translation by `η`. -/
def mulChar (E : AdmissibleSquare μ K) (η : PontryaginDual G) :
    AdmissibleSquare μ ((η * ·) '' K) where
  e := fun x => E.e x * ((η x : Circle) : ℂ)
  cont := (E.cont).mul (continuous_induced_dom.comp (map_continuous η))
  supp := (E.supp).mono fun x hx => by
    simp only [mem_support] at hx ⊢
    exact fun h0 => hx (by rw [h0, zero_mul])
  transform_im := fun χ => by
    rw [fourierTransform_mul_char μ E.e η χ]
    exact E.transform_im (χ / η)
  transform_nonneg := fun χ => by
    rw [fourierTransform_mul_char μ E.e η χ]
    exact E.transform_nonneg (χ / η)
  lower := by
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [fourierTransform_mul_char μ E.e η (η * ψ), mul_div_cancel_left]
    exact E.lower ψ hψ
  σ := E.σ.map (Homeomorph.mulLeft η).toMeasurableEquiv
  finite := by
    haveI := E.finite
    exact Measure.isFiniteMeasure_map (E.σ) _
  regular := by
    haveI := E.regular
    rw [show (E.σ).map ⇑(Homeomorph.mulLeft η).toMeasurableEquiv
        = (E.σ).map ⇑(Homeomorph.mulLeft η) by
      rw [Homeomorph.toMeasurableEquiv_coe]]
    exact Measure.Regular.map (Homeomorph.mulLeft η)
  ne_zero := by
    intro h0
    refine E.ne_zero (Measure.measure_univ_eq_zero.mp ?_)
    have h1 : ((E.σ).map ⇑(Homeomorph.mulLeft η).toMeasurableEquiv) Set.univ
        = (E.σ) Set.univ := by
      rw [Measure.map_apply (Homeomorph.mulLeft η).toMeasurableEquiv.measurable
        MeasurableSet.univ, Set.preimage_univ]
    rw [h0] at h1
    simpa using h1.symm
  rep := fun x => by
    haveI := E.finite
    have h1 : ∫ χ, (χ x : ℂ) ∂((E.σ).map (Homeomorph.mulLeft η).toMeasurableEquiv)
        = ∫ χ, (((Homeomorph.mulLeft η).toMeasurableEquiv χ) x : ℂ) ∂(E.σ) :=
      MeasureTheory.integral_map_equiv _ _
    have h2 : ∀ χ : PontryaginDual G,
        ((((Homeomorph.mulLeft η).toMeasurableEquiv χ) x : Circle) : ℂ)
          = ((η x : Circle) : ℂ) * ((χ x : Circle) : ℂ) := fun χ => by
      show (((η * χ) x : Circle) : ℂ) = _
      rw [show (η * χ) x = η x * χ x from rfl, Circle.coe_mul]
    rw [h1]
    refine Eq.symm ?_
    calc ∫ χ, (((Homeomorph.mulLeft η).toMeasurableEquiv χ) x : ℂ) ∂(E.σ)
        = ∫ χ, ((η x : Circle) : ℂ) * ((χ x : Circle) : ℂ) ∂(E.σ) :=
          integral_congr_ae (Eventually.of_forall fun χ => h2 χ)
      _ = ((η x : Circle) : ℂ) * ∫ χ, (χ x : ℂ) ∂(E.σ) := integral_const_mul _ _
      _ = E.e x * ((η x : Circle) : ℂ) := by rw [← E.rep x]; ring

theorem mulChar_transform (E : AdmissibleSquare μ K) (η χ : PontryaginDual G) :
    fourierTransform μ (E.mulChar μ η).e χ = fourierTransform μ E.e (χ / η) :=
  fourierTransform_mul_char μ E.e η χ

theorem mulChar_σ (E : AdmissibleSquare μ K) (η : PontryaginDual G) :
    (E.mulChar μ η).σ = (E.σ).map (Homeomorph.mulLeft η).toMeasurableEquiv := rfl

end AdmissibleSquare

/-! ### The pairing against an admissible square -/

namespace AdmissibleSquare

variable {K K' : Set (PontryaginDual G)}

/-- The pairing of a real function on the dual against an admissible square:
`E.pairing γ = ∫ χ, γ(χ) / (𝓕e χ).re ∂σₑ`. -/
def pairing (E : AdmissibleSquare μ K) (γ : PontryaginDual G → ℝ) : ℝ :=
  ∫ χ, γ χ / (fourierTransform μ E.e χ).re ∂(E.σ)

theorem continuous_div_re (E : AdmissibleSquare μ K) {γ : PontryaginDual G → ℝ}
    (hγc : Continuous γ) (hγK : tsupport γ ⊆ K) :
    Continuous fun χ => γ χ / (fourierTransform μ E.e χ).re :=
  hγc.div_of_tsupport_ne_zero (Complex.continuous_re.comp (E.continuous_transform μ))
    fun _χ hχ => E.re_transform_ne_zero μ (hγK hχ)

theorem integrable_div_re (E : AdmissibleSquare μ K) {γ : PontryaginDual G → ℝ}
    (hγc : Continuous γ) (hγs : HasCompactSupport γ) (hγK : tsupport γ ⊆ K) :
    Integrable (fun χ => γ χ / (fourierTransform μ E.e χ).re) (E.σ) := by
  haveI := E.finite
  exact (E.continuous_div_re μ hγc hγK).integrable_of_hasCompactSupport
    (hγs.mono (by rw [support_div]; exact Set.inter_subset_left))

/-- **Well-definedness of the dual Haar pairing**: two admissible squares assign the same
pairing to any `C_c` function supported in both of their compact sets.  This is the heart of
the construction of the dual Haar measure; it follows from the symmetric identity applied to
the compactly supported quotient `γ / (𝓕e ⬝ 𝓕e')`. -/
theorem pairing_congr (E : AdmissibleSquare μ K) (E' : AdmissibleSquare μ K')
    {γ : PontryaginDual G → ℝ} (hγc : Continuous γ) (hγs : HasCompactSupport γ)
    (hγK : tsupport γ ⊆ K) (hγK' : tsupport γ ⊆ K') :
    E.pairing μ γ = E'.pairing μ γ := by
  haveI := E.finite
  haveI := E.regular
  haveI := E'.finite
  haveI := E'.regular
  set u : PontryaginDual G → ℂ := fourierTransform μ E.e with hudef
  set u' : PontryaginDual G → ℂ := fourierTransform μ E'.e with hu'def
  have huc : Continuous u := E.continuous_transform μ
  have hu'c : Continuous u' := E'.continuous_transform μ
  set γC : PontryaginDual G → ℂ := fun χ => ((γ χ : ℝ) : ℂ) with hγCdef
  have hγCc : Continuous γC := Complex.continuous_ofReal.comp hγc
  have hγCs : HasCompactSupport γC := hγs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hγCsupp : tsupport γC = tsupport γ := by
    unfold tsupport
    congr 1
    ext χ
    simp only [mem_support, hγCdef, ne_eq, Complex.ofReal_eq_zero]
  -- the compactly supported quotient
  have hden : ∀ χ ∈ tsupport γC, u χ * u' χ ≠ 0 := fun χ hχ => by
    rw [hγCsupp] at hχ
    exact mul_ne_zero (E.transform_ne_zero μ (hγK hχ)) (E'.transform_ne_zero μ (hγK' hχ))
  have hbc : Continuous fun χ => γC χ / (u χ * u' χ) :=
    hγCc.div_of_tsupport_ne_zero (huc.mul hu'c) hden
  have hbs : HasCompactSupport fun χ => γC χ / (u χ * u' χ) :=
    hγCs.mono (by rw [support_div]; exact Set.inter_subset_left)
  set B : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun χ => γC χ / (u χ * u' χ), hbc⟩, hbs.is_zero_at_infty⟩ with hBdef
  -- the symmetric identity for `B`
  have hsymm := integral_c0_mul_fourierTransform_symm μ (E.cont) (E.supp) (E.σ)
    (E.rep) (E'.integrable μ) (E'.σ) (E'.rep) B
  -- pointwise collapse on both sides
  have hL : ∫ χ, B χ * fourierTransform μ E'.e χ ∂(E.σ) = ∫ χ, γC χ / u χ ∂(E.σ) := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show γC χ / (u χ * u' χ) * u' χ = γC χ / u χ
    by_cases hχ : χ ∈ tsupport γ
    · have hu0 : u χ ≠ 0 := E.transform_ne_zero μ (hγK hχ)
      have hu'0 : u' χ ≠ 0 := E'.transform_ne_zero μ (hγK' hχ)
      field_simp
    · rw [show γC χ = 0 by
        rw [hγCdef]
        simp [image_eq_zero_of_notMem_tsupport hχ], zero_div, zero_div, zero_mul]
  have hR : ∫ χ, B χ * fourierTransform μ E.e χ ∂(E'.σ)
      = ∫ χ, γC χ / u' χ ∂(E'.σ) := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show γC χ / (u χ * u' χ) * u χ = γC χ / u' χ
    by_cases hχ : χ ∈ tsupport γ
    · have hu0 : u χ ≠ 0 := E.transform_ne_zero μ (hγK hχ)
      have hu'0 : u' χ ≠ 0 := E'.transform_ne_zero μ (hγK' hχ)
      field_simp
    · rw [show γC χ = 0 by
        rw [hγCdef]
        simp [image_eq_zero_of_notMem_tsupport hχ], zero_div, zero_div, zero_mul]
  -- convert to real pairings
  have hside : ∀ {K₀ : Set (PontryaginDual G)} (F : AdmissibleSquare μ K₀),
      ∫ χ, γC χ / fourierTransform μ F.e χ ∂(F.σ)
        = ((∫ χ, γ χ / (fourierTransform μ F.e χ).re ∂(F.σ) : ℝ) : ℂ) := by
    intro K₀ F
    rw [show (fun χ => γC χ / fourierTransform μ F.e χ)
        = fun χ => ((γ χ / (fourierTransform μ F.e χ).re : ℝ) : ℂ) from funext fun χ => by
      rw [Complex.ofReal_div, ← F.transform_eq μ χ]]
    exact integral_ofReal
  have hfin : ((E.pairing μ γ : ℝ) : ℂ) = ((E'.pairing μ γ : ℝ) : ℂ) := by
    calc ((E.pairing μ γ : ℝ) : ℂ)
        = ∫ χ, γC χ / u χ ∂(E.σ) := (hside E).symm
      _ = ∫ χ, B χ * fourierTransform μ E'.e χ ∂(E.σ) := hL.symm
      _ = ∫ χ, B χ * fourierTransform μ E.e χ ∂(E'.σ) := hsymm
      _ = ∫ χ, γC χ / u' χ ∂(E'.σ) := hR
      _ = ((E'.pairing μ γ : ℝ) : ℂ) := hside E'
  exact_mod_cast hfin

end AdmissibleSquare

end AdmissibleSquares

/-! ### The dual Haar functional and the dual Haar measure -/

section DualHaar

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- A choice of admissible square for the support of a compactly supported function. -/
private noncomputable def dualSquare (γ : C_c(PontryaginDual G, ℝ)) :
    AdmissibleSquare μ (tsupport ⇑γ) :=
  (exists_admissibleSquare μ γ.hasCompactSupport).some

/-- The evaluation of the dual Haar functional against the chosen square only depends on
the function, not on the (admissible) square used to compute it. -/
private theorem dualSquare_pairing_eq {K : Set (PontryaginDual G)} (E : AdmissibleSquare μ K)
    (γ : C_c(PontryaginDual G, ℝ)) (hγK : tsupport ⇑γ ⊆ K) :
    (dualSquare μ γ).pairing μ ⇑γ = E.pairing μ ⇑γ :=
  (dualSquare μ γ).pairing_congr μ E (map_continuous γ) γ.hasCompactSupport subset_rfl hγK

/-- **The dual Haar functional** `Λ γ = ∫ χ, γ(χ) / (𝓕e χ).re ∂σₑ`, as a positive linear
functional on `C_c(Ĝ, ℝ)`, where `e` is any admissible square for `tsupport γ`. -/
private def dualLambda : C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ where
  toFun := fun γ => (dualSquare μ γ).pairing μ ⇑γ
  map_add' := fun γ δ => by
    have hK : IsCompact (tsupport ⇑γ ∪ tsupport ⇑δ) :=
      γ.hasCompactSupport.union δ.hasCompactSupport
    obtain ⟨E⟩ := exists_admissibleSquare μ hK
    have hγ : tsupport ⇑γ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_left
    have hδ : tsupport ⇑δ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_right
    have hγδ : tsupport ⇑(γ + δ) ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := by
      refine subset_trans ?_ (tsupport_add ⇑γ ⇑δ)
      exact closure_mono fun χ hχ => by
        simp only [mem_support] at hχ ⊢
        exact hχ
    rw [dualSquare_pairing_eq μ E (γ + δ) hγδ, dualSquare_pairing_eq μ E γ hγ,
      dualSquare_pairing_eq μ E δ hδ]
    show ∫ χ, (γ + δ) χ / (fourierTransform μ E.e χ).re ∂E.σ
      = (∫ χ, γ χ / (fourierTransform μ E.e χ).re ∂E.σ)
        + ∫ χ, δ χ / (fourierTransform μ E.e χ).re ∂E.σ
    rw [← integral_add (E.integrable_div_re μ (map_continuous γ) γ.hasCompactSupport hγ)
      (E.integrable_div_re μ (map_continuous δ) δ.hasCompactSupport hδ)]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show (γ + δ) χ / (fourierTransform μ E.e χ).re
      = γ χ / (fourierTransform μ E.e χ).re + δ χ / (fourierTransform μ E.e χ).re
    rw [CompactlySupportedContinuousMap.add_apply, add_div]
  map_smul' := fun c γ => by
    have hsub : tsupport ⇑(c • γ) ⊆ tsupport ⇑γ := by
      refine closure_mono fun χ hχ => ?_
      simp only [mem_support, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul] at hχ ⊢
      exact fun h0 => hχ (by rw [h0, mul_zero])
    rw [RingHom.id_apply]
    rw [show (dualSquare μ (c • γ)).pairing μ ⇑(c • γ)
      = (dualSquare μ γ).pairing μ ⇑(c • γ) from
      (dualSquare μ (c • γ)).pairing_congr μ (dualSquare μ γ) (map_continuous _)
        (c • γ).hasCompactSupport subset_rfl hsub]
    show ∫ χ, (c • γ) χ / (fourierTransform μ (dualSquare μ γ).e χ).re
        ∂(dualSquare μ γ).σ
      = c • ∫ χ, γ χ / (fourierTransform μ (dualSquare μ γ).e χ).re ∂(dualSquare μ γ).σ
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show (c • γ) χ / (fourierTransform μ (dualSquare μ γ).e χ).re
      = c * (γ χ / (fourierTransform μ (dualSquare μ γ).e χ).re)
    rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc]
  monotone' := fun γ δ hγδ => by
    have hK : IsCompact (tsupport ⇑γ ∪ tsupport ⇑δ) :=
      γ.hasCompactSupport.union δ.hasCompactSupport
    obtain ⟨E⟩ := exists_admissibleSquare μ hK
    have hγ : tsupport ⇑γ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_left
    have hδ : tsupport ⇑δ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_right
    show (dualSquare μ γ).pairing μ ⇑γ ≤ (dualSquare μ δ).pairing μ ⇑δ
    rw [dualSquare_pairing_eq μ E γ hγ, dualSquare_pairing_eq μ E δ hδ]
    refine integral_mono
      (E.integrable_div_re μ (map_continuous γ) γ.hasCompactSupport hγ)
      (E.integrable_div_re μ (map_continuous δ) δ.hasCompactSupport hδ) fun χ => ?_
    show γ χ / (fourierTransform μ E.e χ).re ≤ δ χ / (fourierTransform μ E.e χ).re
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hγδ χ) (inv_nonneg.mpr (E.transform_nonneg χ))

@[simp]
private theorem dualLambda_apply (γ : C_c(PontryaginDual G, ℝ)) :
    dualLambda μ γ = (dualSquare μ γ).pairing μ ⇑γ := rfl

/-- **The dual Haar measure** on the Pontryagin dual, as the Riesz–Markov–Kakutani measure
of the dual Haar functional `dualLambda μ`. -/
def dualHaar : Measure (PontryaginDual G) :=
  RealRMK.rieszMeasure (dualLambda μ)

instance dualHaar_regular : (dualHaar μ).Regular :=
  RealRMK.regular_rieszMeasure _

/-- The dual Haar measure represents the dual Haar functional. -/
private theorem integral_cc_dualHaar (γ : C_c(PontryaginDual G, ℝ)) :
    ∫ χ, γ χ ∂(dualHaar μ) = dualLambda μ γ :=
  RealRMK.integral_rieszMeasure _ γ

/-- Integration of a real `C_c` function against the dual Haar measure is computed by the
pairing against **any** admissible square for its support. -/
theorem integral_dualHaar_eq_pairing {K : Set (PontryaginDual G)}
    (E : AdmissibleSquare μ K) {γ : PontryaginDual G → ℝ} (hγc : Continuous γ)
    (hγs : HasCompactSupport γ) (hγK : tsupport γ ⊆ K) :
    ∫ χ, γ χ ∂(dualHaar μ)
      = ∫ χ, γ χ / (fourierTransform μ E.e χ).re ∂E.σ := by
  set γcc : C_c(PontryaginDual G, ℝ) := ⟨⟨γ, hγc⟩, hγs⟩ with hγccdef
  have h1 : ∫ χ, γ χ ∂(dualHaar μ) = dualLambda μ γcc := integral_cc_dualHaar μ γcc
  rw [h1, dualLambda_apply]
  exact (dualSquare μ γcc).pairing_congr μ E hγc hγs subset_rfl hγK

/-- The complex-valued version of `integral_dualHaar_eq_pairing`: integration of a complex
`C_c` function against the dual Haar measure is the integral of the quotient by the (real,
nonvanishing) transform of any admissible square against its Bochner measure. -/
theorem AdmissibleSquare.integral_dualHaar_eq_div {K : Set (PontryaginDual G)}
    (E : AdmissibleSquare μ K) {w : PontryaginDual G → ℂ} (hwc : Continuous w)
    (hws : HasCompactSupport w) (hwK : tsupport w ⊆ K) :
    ∫ χ, w χ ∂(dualHaar μ) = ∫ χ, w χ / fourierTransform μ E.e χ ∂E.σ := by
  haveI := E.finite
  set u : PontryaginDual G → ℂ := fourierTransform μ E.e with hudef
  have huc : Continuous u := E.continuous_transform μ
  have hune : ∀ χ ∈ tsupport w, u χ ≠ 0 := fun χ hχ => E.transform_ne_zero μ (hwK hχ)
  -- real and imaginary parts of `w`
  have hwrec : Continuous fun χ => (w χ).re := Complex.continuous_re.comp hwc
  have hwimc : Continuous fun χ => (w χ).im := Complex.continuous_im.comp hwc
  have hwres : HasCompactSupport fun χ => (w χ).re :=
    hws.comp_left (g := Complex.re) Complex.zero_re
  have hwims : HasCompactSupport fun χ => (w χ).im :=
    hws.comp_left (g := Complex.im) Complex.zero_im
  have hwreK : tsupport (fun χ => (w χ).re) ⊆ K := by
    refine subset_trans (closure_mono fun χ hχ => ?_) hwK
    simp only [mem_support] at hχ ⊢
    exact fun h0 => hχ (by rw [h0, Complex.zero_re])
  have hwimK : tsupport (fun χ => (w χ).im) ⊆ K := by
    refine subset_trans (closure_mono fun χ hχ => ?_) hwK
    simp only [mem_support] at hχ ⊢
    exact fun h0 => hχ (by rw [h0, Complex.zero_im])
  -- integrability on both sides
  have hwint : Integrable w (dualHaar μ) := hwc.integrable_of_hasCompactSupport hws
  have hdivc : Continuous fun χ => w χ / u χ := hwc.div_of_tsupport_ne_zero huc hune
  have hdivs : HasCompactSupport fun χ => w χ / u χ :=
    hws.mono (by rw [support_div]; exact Set.inter_subset_left)
  have hdivint : Integrable (fun χ => w χ / u χ) E.σ :=
    hdivc.integrable_of_hasCompactSupport hdivs
  -- the pointwise real/imaginary parts of the quotient
  have hueq : ∀ χ, u χ = (((u χ).re : ℝ) : ℂ) := fun χ => E.transform_eq μ χ
  have hptre : ∀ χ, (w χ / u χ).re = (w χ).re / (u χ).re := fun χ => by
    conv_lhs => rw [hueq χ]
    exact Complex.div_ofReal_re _ _
  have hptim : ∀ χ, (w χ / u χ).im = (w χ).im / (u χ).re := fun χ => by
    conv_lhs => rw [hueq χ]
    exact Complex.div_ofReal_im _ _
  refine Complex.ext ?_ ?_
  · calc (∫ χ, w χ ∂(dualHaar μ)).re
        = ∫ χ, (w χ).re ∂(dualHaar μ) := by
          simp_rw [← RCLike.re_to_complex]
          exact (integral_re hwint).symm
      _ = ∫ χ, (w χ).re / (u χ).re ∂E.σ :=
          integral_dualHaar_eq_pairing μ E hwrec hwres hwreK
      _ = ∫ χ, (w χ / u χ).re ∂E.σ :=
          integral_congr_ae (Eventually.of_forall fun χ => (hptre χ).symm)
      _ = (∫ χ, w χ / u χ ∂E.σ).re := by
          simp_rw [← RCLike.re_to_complex]
          exact integral_re hdivint
  · calc (∫ χ, w χ ∂(dualHaar μ)).im
        = ∫ χ, (w χ).im ∂(dualHaar μ) := by
          simp_rw [← RCLike.im_to_complex]
          exact (integral_im hwint).symm
      _ = ∫ χ, (w χ).im / (u χ).re ∂E.σ :=
          integral_dualHaar_eq_pairing μ E hwimc hwims hwimK
      _ = ∫ χ, (w χ / u χ).im ∂E.σ :=
          integral_congr_ae (Eventually.of_forall fun χ => (hptim χ).symm)
      _ = (∫ χ, w χ / u χ ∂E.σ).im := by
          simp_rw [← RCLike.im_to_complex]
          exact integral_im hdivint

/-! ### Translation invariance -/

/-- Invariance of the dual Haar functional under translation of the argument, proved by
transporting an admissible square along the modulation `AdmissibleSquare.mulChar`. -/
theorem integral_comp_mulLeft_dualHaar {γ : PontryaginDual G → ℝ} (hγc : Continuous γ)
    (hγs : HasCompactSupport γ) (η : PontryaginDual G) :
    ∫ χ, γ (η * χ) ∂(dualHaar μ) = ∫ χ, γ χ ∂(dualHaar μ) := by
  have hγηc : Continuous fun χ : PontryaginDual G => γ (η * χ) :=
    hγc.comp (continuous_const.mul continuous_id)
  have hsupp : tsupport (fun χ : PontryaginDual G => γ (η * χ))
      = ⇑(Homeomorph.mulLeft η) ⁻¹' tsupport γ := by
    rw [show (fun χ : PontryaginDual G => γ (η * χ)) = γ ∘ ⇑(Homeomorph.mulLeft η) from rfl]
    exact tsupport_comp_eq_preimage γ (Homeomorph.mulLeft η)
  have hγηs : HasCompactSupport fun χ : PontryaginDual G => γ (η * χ) := by
    show IsCompact (tsupport fun χ : PontryaginDual G => γ (η * χ))
    rw [hsupp]
    exact (Homeomorph.mulLeft η).isCompact_preimage.mpr hγs
  obtain ⟨E⟩ := exists_admissibleSquare μ
    (hγηs : IsCompact (tsupport fun χ : PontryaginDual G => γ (η * χ)))
  haveI := E.finite
  -- `tsupport γ` is contained in the compact set of the modulated square
  have himg : tsupport γ ⊆ (η * ·) '' (tsupport fun χ : PontryaginDual G => γ (η * χ)) := by
    intro χ hχ
    refine ⟨η⁻¹ * χ, ?_, by show η * (η⁻¹ * χ) = χ; rw [mul_inv_cancel_left]⟩
    rw [hsupp]
    show (Homeomorph.mulLeft η) (η⁻¹ * χ) ∈ tsupport γ
    rw [show (Homeomorph.mulLeft η) (η⁻¹ * χ) = η * (η⁻¹ * χ) from rfl, mul_inv_cancel_left]
    exact hχ
  rw [integral_dualHaar_eq_pairing μ (E.mulChar μ η) hγc hγs himg,
    integral_dualHaar_eq_pairing μ E hγηc hγηs subset_rfl]
  show ∫ χ, γ (η * χ) / (fourierTransform μ E.e χ).re ∂E.σ
    = ∫ χ, γ χ / (fourierTransform μ (E.mulChar μ η).e χ).re ∂(E.mulChar μ η).σ
  have h1 : ∫ χ, γ χ / (fourierTransform μ (E.mulChar μ η).e χ).re ∂(E.mulChar μ η).σ
      = ∫ ψ, γ ((Homeomorph.mulLeft η).toMeasurableEquiv ψ)
          / (fourierTransform μ (E.mulChar μ η).e
              ((Homeomorph.mulLeft η).toMeasurableEquiv ψ)).re ∂E.σ :=
    MeasureTheory.integral_map_equiv _ _
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun ψ => ?_)
  show γ (η * ψ) / (fourierTransform μ E.e ψ).re
    = γ (η * ψ) / (fourierTransform μ (E.mulChar μ η).e (η * ψ)).re
  rw [E.mulChar_transform μ η (η * ψ), mul_div_cancel_left]

instance dualHaar_isMulLeftInvariant : (dualHaar μ).IsMulLeftInvariant := by
  refine ⟨fun η => ?_⟩
  have hcoe : ((η * ·) : PontryaginDual G → PontryaginDual G)
      = ⇑(Homeomorph.mulLeft η).toMeasurableEquiv := by
    rw [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft]
  haveI : (Measure.map (η * ·) (dualHaar μ)).Regular := by
    rw [show Measure.map (η * ·) (dualHaar μ)
        = Measure.map (⇑(Homeomorph.mulLeft η)) (dualHaar μ) by
      rw [Homeomorph.coe_mulLeft]]
    exact Measure.Regular.map (Homeomorph.mulLeft η)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun γ => ?_
  have h1 : ∫ χ, γ χ ∂(Measure.map (η * ·) (dualHaar μ))
      = ∫ χ, γ (η * χ) ∂(dualHaar μ) := by
    rw [hcoe]
    exact MeasureTheory.integral_map_equiv _ _
  rw [h1]
  exact integral_comp_mulLeft_dualHaar μ (map_continuous γ) γ.hasCompactSupport η

end DualHaar

/-! ### The density identity -/

section DensityIdentity

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- **The density identity.**  For `f` integrable with Bochner measure `σ_f` and every
complex `C_c` function `a` on the dual group,

`∫ χ, a(χ) ⬝ 𝓕f(χ) ∂(dualHaar μ) = ∫ χ, a(χ) ∂σ_f`.

This identifies `dualHaar μ` as the measure for which `𝓕f` is the density of `σ_f`. -/
theorem integral_cc_mul_fourierTransform_dualHaar
    (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf] [σf.InnerRegularCompactLTTop]
    {f : G → ℂ} (hfi : Integrable f μ) (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    {a : PontryaginDual G → ℂ} (hac : Continuous a) (has : HasCompactSupport a) :
    ∫ χ, a χ * fourierTransform μ f χ ∂(dualHaar μ) = ∫ χ, a χ ∂σf := by
  obtain ⟨E⟩ := exists_admissibleSquare μ (has : IsCompact (tsupport a))
  haveI := E.finite
  haveI := E.regular
  have huc : Continuous (fourierTransform μ E.e) := E.continuous_transform μ
  have hune : ∀ χ ∈ tsupport a, fourierTransform μ E.e χ ≠ 0 := fun χ hχ =>
    E.transform_ne_zero μ hχ
  have hfour_c : Continuous (fourierTransform μ f) := continuous_fourierTransform μ hfi
  -- the compactly supported quotient `b = a / 𝓕e`
  have hbc : Continuous fun χ => a χ / fourierTransform μ E.e χ :=
    hac.div_of_tsupport_ne_zero huc hune
  have hbs : HasCompactSupport fun χ => a χ / fourierTransform μ E.e χ :=
    has.mono (by rw [support_div]; exact Set.inter_subset_left)
  set B : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun χ => a χ / fourierTransform μ E.e χ, hbc⟩, hbs.is_zero_at_infty⟩ with hBdef
  -- Step 1: complex evaluation of the `C_c` function `a ⬝ 𝓕f` against `dualHaar μ`
  have h1 : ∫ χ, a χ * fourierTransform μ f χ ∂(dualHaar μ)
      = ∫ χ, (a χ * fourierTransform μ f χ) / fourierTransform μ E.e χ ∂E.σ := by
    refine E.integral_dualHaar_eq_div μ (hac.mul hfour_c) has.mul_right ?_
    exact tsupport_mul_subset_left
  -- Step 2: pointwise rearrangement
  have h2 : ∫ χ, (a χ * fourierTransform μ f χ) / fourierTransform μ E.e χ ∂E.σ
      = ∫ χ, B χ * fourierTransform μ f χ ∂E.σ := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show (a χ * fourierTransform μ f χ) / fourierTransform μ E.e χ
      = a χ / fourierTransform μ E.e χ * fourierTransform μ f χ
    rw [mul_div_right_comm]
  -- Step 3: the symmetric identity
  have h3 : ∫ χ, B χ * fourierTransform μ f χ ∂E.σ
      = ∫ χ, B χ * fourierTransform μ E.e χ ∂σf :=
    integral_c0_mul_fourierTransform_symm μ E.cont E.supp E.σ E.rep hfi σf hrep B
  -- Step 4: collapse the quotient
  have h4 : ∫ χ, B χ * fourierTransform μ E.e χ ∂σf = ∫ χ, a χ ∂σf := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show a χ / fourierTransform μ E.e χ * fourierTransform μ E.e χ = a χ
    by_cases hχ : fourierTransform μ E.e χ = 0
    · have ha0 : a χ = 0 := by
        by_contra hane
        exact hune χ (subset_tsupport a (mem_support.mpr hane)) hχ
      rw [ha0, zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ hχ]
  rw [h1, h2, h3, h4]

end DensityIdentity

/-! ### The dual Haar measure is a Haar measure -/

section HaarInstances

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

instance dualHaar_neZero : NeZero (dualHaar μ) := by
  constructor
  intro h0
  -- an admissible square with nonzero Bochner measure
  obtain ⟨E⟩ := exists_admissibleSquare μ
    (isCompact_singleton : IsCompact ({1} : Set (PontryaginDual G)))
  haveI := E.finite
  haveI := E.regular
  -- a compact set of positive `σ`-measure and a Urysohn function above it
  obtain ⟨Q, hQcomp, hQne⟩ := MeasureTheory.Measure.Regular.exists_isCompact_not_null.mpr
    E.ne_zero
  obtain ⟨a, ha1, -, has, ha01⟩ :=
    exists_continuous_one_zero_of_isCompact hQcomp isClosed_empty (Set.disjoint_empty Q)
  have haC : Continuous fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp a.continuous
  have haCs : HasCompactSupport fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    has.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  -- the density identity for `f = E.e`
  have h6 := integral_cc_mul_fourierTransform_dualHaar μ E.σ (E.integrable μ) E.rep haC haCs
  rw [h0] at h6
  simp only [integral_zero_measure] at h6
  -- but `∫ a ∂σ ≥ σ.real Q > 0`
  have haint : Integrable (⇑a) E.σ := a.continuous.integrable_of_hasCompactSupport has
  have hge : E.σ.real Q ≤ ∫ χ, a χ ∂E.σ := by
    calc E.σ.real Q = ∫ _χ in Q, (1 : ℝ) ∂E.σ := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ χ in Q, a χ ∂E.σ := by
          refine (setIntegral_congr_fun hQcomp.measurableSet fun χ hχ => ?_).symm
          exact ha1 hχ
      _ ≤ ∫ χ, a χ ∂E.σ :=
          setIntegral_le_integral haint (Eventually.of_forall fun χ => (ha01 χ).1)
  have hQpos : 0 < E.σ.real Q :=
    ENNReal.toReal_pos hQne (measure_ne_top E.σ Q)
  have hcast : ((∫ χ, a χ ∂E.σ : ℝ) : ℂ) = 0 := by
    rw [← h6.symm]
    exact (show ∫ χ, ((a χ : ℝ) : ℂ) ∂E.σ = ((∫ χ, a χ ∂E.σ : ℝ) : ℂ) from
      integral_ofReal).symm
  have : (∫ χ, a χ ∂E.σ : ℝ) = 0 := by exact_mod_cast hcast
  linarith

instance dualHaar_isOpenPosMeasure : (dualHaar μ).IsOpenPosMeasure :=
  isOpenPosMeasure_of_mulLeftInvariant_of_regular

instance dualHaar_isHaarMeasure : (dualHaar μ).IsHaarMeasure :=
  { lt_top_of_isCompact := fun _K hK => hK.measure_lt_top
    toIsMulLeftInvariant := dualHaar_isMulLeftInvariant μ
    toIsOpenPosMeasure := dualHaar_isOpenPosMeasure μ }

end HaarInstances

/-! ### The Fourier transform of a positive-type function is real and nonnegative -/

section TransformReal

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- A function of positive type is invariant under the star involution. -/
theorem _root_.IsPositiveType.mstar_eq {f : G → ℂ} (hf : IsPositiveType f) : mstar f = f :=
  funext fun x => by rw [mstar_apply, hf.apply_inv x, Complex.conj_conj]

/-- The Fourier transform of a function of positive type is real. -/
theorem _root_.IsPositiveType.fourierTransform_im {f : G → ℂ} (hf : IsPositiveType f)
    (χ : PontryaginDual G) : (fourierTransform μ f χ).im = 0 := by
  have h := fourierTransform_mstar μ f χ
  rw [hf.mstar_eq] at h
  exact Complex.conj_eq_iff_im.mp h.symm

variable (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf]
  [σf.InnerRegularCompactLTTop] {f : G → ℂ}

/-- **The real form of the density identity**: for real `C_c` functions `a`,
`∫ χ, a(χ) ⬝ (𝓕f χ).re ∂(dualHaar μ) = ∫ χ, a(χ) ∂σ_f`. -/
theorem integral_cc_mul_re_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    {a : PontryaginDual G → ℝ} (hac : Continuous a) (has : HasCompactSupport a) :
    ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ) = ∫ χ, a χ ∂σf := by
  have haC : Continuous fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hac
  have haCs : HasCompactSupport fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    has.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have h6 := integral_cc_mul_fourierTransform_dualHaar μ σf hfi hrep haC haCs
  have hint : Integrable (fun χ => ((a χ : ℝ) : ℂ) * fourierTransform μ f χ) (dualHaar μ) :=
    (haC.mul (continuous_fourierTransform μ hfi)).integrable_of_hasCompactSupport
      haCs.mul_right
  calc ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
      = ∫ χ, (((a χ : ℝ) : ℂ) * fourierTransform μ f χ).re ∂(dualHaar μ) := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show a χ * (fourierTransform μ f χ).re = (((a χ : ℝ) : ℂ) * fourierTransform μ f χ).re
        rw [Complex.re_ofReal_mul]
    _ = (∫ χ, ((a χ : ℝ) : ℂ) * fourierTransform μ f χ ∂(dualHaar μ)).re := by
        simp_rw [← RCLike.re_to_complex]
        exact integral_re hint
    _ = (∫ χ, ((a χ : ℝ) : ℂ) ∂σf).re := by rw [h6]
    _ = ∫ χ, a χ ∂σf := by
        rw [show ∫ χ, ((a χ : ℝ) : ℂ) ∂σf = ((∫ χ, a χ ∂σf : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]

/-- **Nonnegativity of the transform**: the Fourier transform of a function with a Bochner
representation is (real and) nonnegative. -/
theorem _root_.PontryaginDual.fourierTransform_re_nonneg (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) (χ : PontryaginDual G) :
    0 ≤ (fourierTransform μ f χ).re := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  refine hFc.nonneg_of_forall_integral_cc_nonneg (dualHaar μ) (fun a hac has ha0 => ?_) χ
  rw [integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has]
  exact integral_nonneg ha0

/-- The Fourier transform of a function with a Bochner representation coincides with the
coercion of its real part. -/
theorem _root_.PontryaginDual.fourierTransform_eq_ofReal_re
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) (χ : PontryaginDual G) :
    fourierTransform μ f χ = (((fourierTransform μ f χ).re : ℝ) : ℂ) := by
  have hpt : IsPositiveType f := by
    rw [show f = fun x => ∫ χ, (χ x : ℂ) ∂σf from funext hrep]
    exact isPositiveType_integral_char σf
  exact Complex.ext (Complex.ofReal_re _).symm
    (by rw [Complex.ofReal_im, hpt.fourierTransform_im μ χ])

/-- The `C_c` cutoffs capture almost all the mass of a finite regular measure: for `ε > 0`
there is a `C_c` function `0 ≤ a ≤ 1` with `∫ a ∂σ_f ≥ σ_f(Ĝ) - ε` (with the support
control needed for the tail estimates). -/
theorem exists_cutoff_integral_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ a : PontryaginDual G → ℝ, Continuous a ∧ HasCompactSupport a ∧
      (∀ χ, 0 ≤ a χ ∧ a χ ≤ 1) ∧ σf.real Set.univ - ε ≤ ∫ χ, a χ ∂σf := by
  obtain ⟨Q, -, hQcomp, hQlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (μ := σf) (measure_ne_top σf _) (by positivity : ENNReal.ofReal ε ≠ 0)
  obtain ⟨a, ha1, -, has, ha01⟩ :=
    exists_continuous_one_zero_of_isCompact hQcomp isClosed_empty (Set.disjoint_empty Q)
  have haint : Integrable (⇑a) σf := a.continuous.integrable_of_hasCompactSupport has
  refine ⟨⇑a, a.continuous, has, ha01, ?_⟩
  have h1 : σf.real Q ≤ ∫ χ, a χ ∂σf := by
    calc σf.real Q = ∫ _χ in Q, (1 : ℝ) ∂σf := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ χ in Q, a χ ∂σf := by
          refine (setIntegral_congr_fun hQcomp.measurableSet fun χ hχ => ?_).symm
          exact ha1 hχ
      _ ≤ ∫ χ, a χ ∂σf :=
          setIntegral_le_integral haint (Eventually.of_forall fun χ => (ha01 χ).1)
  have h2 : σf.real Set.univ - ε ≤ σf.real Q := by
    have h3 : σf Set.univ ≤ σf Q + ENNReal.ofReal ε := hQlt.le
    have h4 : σf.real Set.univ ≤ σf.real Q + ε := by
      calc σf.real Set.univ ≤ (σf Q + ENNReal.ofReal ε).toReal :=
            ENNReal.toReal_mono (by finiteness) h3
        _ = σf.real Q + ε := by
            rw [ENNReal.toReal_add (measure_ne_top σf Q) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hε.le]
            rfl
    linarith
  linarith

end TransformReal

/-! ### Integrability and total mass of the transform -/

section TransformIntegrable

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
variable (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf]
  [σf.InnerRegularCompactLTTop] {f : G → ℂ}

/-- The compact-set bound: `∫⁻_Q (𝓕f).re ∂(dualHaar μ) ≤ σ_f(Ĝ)` for every compact `Q`. -/
private theorem setLIntegral_re_fourierTransform_compact_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) {Q : Set (PontryaginDual G)}
    (hQ : IsCompact Q) :
    ∫⁻ χ in Q, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)
      ≤ ENNReal.ofReal (σf.real Set.univ) := by
  obtain ⟨a, ha1, -, has, ha01⟩ :=
    exists_continuous_one_zero_of_isCompact hQ isClosed_empty (Set.disjoint_empty Q)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
    (a.continuous.mul hFc).integrable_of_hasCompactSupport has.mul_right
  calc ∫⁻ χ in Q, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)
      ≤ ∫⁻ χ, ENNReal.ofReal (a χ * (fourierTransform μ f χ).re) ∂(dualHaar μ) := by
        rw [← lintegral_indicator hQ.measurableSet]
        refine lintegral_mono fun χ => ?_
        by_cases hχ : χ ∈ Q
        · rw [Set.indicator_of_mem hχ, show a χ = 1 from ha1 hχ, one_mul]
        · rw [Set.indicator_of_notMem hχ]
          exact zero_le
    _ = ENNReal.ofReal (∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)) :=
        (ofReal_integral_eq_lintegral_ofReal haF_int
          (Eventually.of_forall fun χ => mul_nonneg (ha01 χ).1 (hF0 χ))).symm
    _ ≤ ENNReal.ofReal (σf.real Set.univ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep a.continuous has]
        calc ∫ χ, a χ ∂σf
            ≤ ∫ _χ, (1 : ℝ) ∂σf :=
              integral_mono (a.continuous.integrable_of_hasCompactSupport has)
                (integrable_const 1) fun χ => (ha01 χ).2
          _ = σf.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]

/-- The weak bound: the super-level sets of `(𝓕f).re` have finite dual Haar measure. -/
private theorem measure_lt_re_fourierTransform_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) {t : ℝ} (ht : 0 < t) :
    (dualHaar μ) {χ | t < (fourierTransform μ f χ).re}
      ≤ ENNReal.ofReal (σf.real Set.univ) / ENNReal.ofReal t := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hopen : IsOpen {χ : PontryaginDual G | t < (fourierTransform μ f χ).re} :=
    isOpen_lt continuous_const hFc
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQsub, hQcomp, hQlt⟩ := hopen.exists_lt_isCompact hcon
  have h1 : ENNReal.ofReal t * (dualHaar μ) Q ≤ ENNReal.ofReal (σf.real Set.univ) := by
    calc ENNReal.ofReal t * (dualHaar μ) Q
        = ∫⁻ _χ in Q, ENNReal.ofReal t ∂(dualHaar μ) := (setLIntegral_const Q _).symm
      _ ≤ ∫⁻ χ in Q, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ) :=
          setLIntegral_mono' hQcomp.measurableSet fun χ hχ =>
            ENNReal.ofReal_le_ofReal (hQsub hχ).le
      _ ≤ ENNReal.ofReal (σf.real Set.univ) :=
          setLIntegral_re_fourierTransform_compact_le μ σf hfi hrep hQcomp
  have h2 : (dualHaar μ) Q ≤ ENNReal.ofReal (σf.real Set.univ) / ENNReal.ofReal t := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    rwa [mul_comm] at h1
  exact absurd h2 (not_le.mpr hQlt)

/-- **The lintegral bound**: `∫⁻ (𝓕f).re ∂(dualHaar μ) ≤ σ_f(Ĝ)`.  The proof exhausts
`{𝓕f > 0}` by the open super-level sets `{𝓕f > 1/(n+1)}`, which have finite dual Haar
measure by the weak bound, and controls each of them via inner regularity and the
compact-set bound. -/
theorem lintegral_ofReal_re_fourierTransform_dualHaar_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    ∫⁻ χ, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)
      ≤ ENNReal.ofReal (σf.real Set.univ) := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  set C : ℝ := ∫ x, ‖f x‖ ∂μ with hCdef
  have hFC : ∀ χ, (fourierTransform μ f χ).re ≤ C := fun χ =>
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_fourierTransform_le μ f χ)
  set g : PontryaginDual G → ℝ≥0∞ := fun χ => ENNReal.ofReal ((fourierTransform μ f χ).re)
    with hgdef
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp hFc.measurable
  set U : ℕ → Set (PontryaginDual G) :=
    fun n => {χ | ((n : ℝ) + 1)⁻¹ < (fourierTransform μ f χ).re} with hUdef
  have hUopen : ∀ n, IsOpen (U n) := fun n => isOpen_lt continuous_const hFc
  have hUmono : Monotone U := by
    intro a b hab χ hχ
    have h1 : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ := by
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hab1 : ((a : ℝ) + 1) ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
        linarith
      exact inv_anti₀ ha1 hab1
    exact lt_of_le_of_lt h1 hχ
  have hUfin : ∀ n, (dualHaar μ) (U n) ≠ ∞ := by
    intro n
    have hbound := measure_lt_re_fourierTransform_le μ σf hfi hrep
      (t := ((n : ℝ) + 1)⁻¹) (by positivity)
    exact ne_top_of_le_ne_top
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)).ne').ne hbound
  -- the pointwise supremum identity
  have hsup : ∀ χ, g χ = ⨆ n, (U n).indicator g χ := by
    intro χ
    rcases eq_or_lt_of_le (hF0 χ) with h0 | hpos
    · have hg0 : g χ = 0 := by
        rw [hgdef]
        simp [← h0]
      have hnot : ∀ n, χ ∉ U n := fun n hn => by
        rw [hUdef] at hn
        have : ((n : ℝ) + 1)⁻¹ < (fourierTransform μ f χ).re := hn
        rw [← h0] at this
        have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      simp [Set.indicator_of_notMem (hnot _), hg0]
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hmem : χ ∈ U n := by
        rw [hUdef]
        show ((n : ℝ) + 1)⁻¹ < (fourierTransform μ f χ).re
        rw [← one_div]
        exact hn
      refine le_antisymm ?_ ?_
      · exact le_iSup_of_le n (le_of_eq (Set.indicator_of_mem hmem g).symm)
      · refine iSup_le fun m => ?_
        by_cases hm : χ ∈ U m
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]
          exact zero_le
  have hmeas' : ∀ n, Measurable ((U n).indicator g) := fun n =>
    hgm.indicator (hUopen n).measurableSet
  have hmono' : Monotone fun n => (U n).indicator g := by
    intro a b hab χ
    show (U a).indicator g χ ≤ (U b).indicator g χ
    by_cases hχ : χ ∈ U a
    · rw [Set.indicator_of_mem hχ, Set.indicator_of_mem (hUmono hab hχ)]
    · rw [Set.indicator_of_notMem hχ]
      exact zero_le
  -- each super-level set carries at most the total mass
  have hUn_le : ∀ n, ∫⁻ χ in U n, g χ ∂(dualHaar μ) ≤ ENNReal.ofReal (σf.real Set.univ) := by
    intro n
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _hlt => ?_
    set ε' : ℝ≥0∞ := (ε : ℝ≥0∞) / (ENNReal.ofReal C + 1) with hε'def
    have hden0 : (ENNReal.ofReal C + 1 : ℝ≥0∞) ≠ 0 := by simp
    have hdent : (ENNReal.ofReal C + 1 : ℝ≥0∞) ≠ ∞ := by
      simp [ENNReal.ofReal_ne_top]
    have hε'0 : ε' ≠ 0 := by
      rw [hε'def]
      simp only [ne_eq, ENNReal.div_eq_zero_iff, not_or]
      exact ⟨by exact_mod_cast hε.ne', hdent⟩
    obtain ⟨Q, hQsub, hQcomp, hQlt⟩ :=
      (hUopen n).measurableSet.exists_isCompact_lt_add (hUfin n) hε'0
    have hdiff : (dualHaar μ) (U n \ Q) < ε' :=
      measure_sdiff_lt_of_lt_add hQcomp.measurableSet.nullMeasurableSet hQsub
        (ne_top_of_le_ne_top (hUfin n) (measure_mono hQsub)) hQlt
    calc ∫⁻ χ in U n, g χ ∂(dualHaar μ)
        = ∫⁻ χ in Q ∪ (U n \ Q), g χ ∂(dualHaar μ) := by
          rw [Set.union_sdiff_cancel hQsub]
      _ = ∫⁻ χ in Q, g χ ∂(dualHaar μ) + ∫⁻ χ in U n \ Q, g χ ∂(dualHaar μ) :=
          lintegral_union ((hUopen n).measurableSet.diff hQcomp.measurableSet)
            Set.disjoint_sdiff_right
      _ ≤ ENNReal.ofReal (σf.real Set.univ) + ENNReal.ofReal C * ε' := by
          refine add_le_add
            (setLIntegral_re_fourierTransform_compact_le μ σf hfi hrep hQcomp) ?_
          calc ∫⁻ χ in U n \ Q, g χ ∂(dualHaar μ)
              ≤ ∫⁻ _χ in U n \ Q, ENNReal.ofReal C ∂(dualHaar μ) :=
                setLIntegral_mono' ((hUopen n).measurableSet.diff hQcomp.measurableSet)
                  fun χ _ => ENNReal.ofReal_le_ofReal (hFC χ)
            _ = ENNReal.ofReal C * (dualHaar μ) (U n \ Q) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal C * ε' := mul_le_mul_right hdiff.le _
      _ ≤ ENNReal.ofReal (σf.real Set.univ) + (ε : ℝ≥0∞) := by
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal C * ε'
              ≤ (ENNReal.ofReal C + 1) * ε' := mul_le_mul_left le_self_add _
            _ = (ε : ℝ≥0∞) := by
                rw [hε'def]
                exact ENNReal.mul_div_cancel hden0 hdent
  calc ∫⁻ χ, g χ ∂(dualHaar μ)
      = ∫⁻ χ, ⨆ n, (U n).indicator g χ ∂(dualHaar μ) := lintegral_congr hsup
    _ = ⨆ n, ∫⁻ χ, (U n).indicator g χ ∂(dualHaar μ) := lintegral_iSup hmeas' hmono'
    _ = ⨆ n, ∫⁻ χ in U n, g χ ∂(dualHaar μ) := by
        refine iSup_congr fun n => ?_
        exact lintegral_indicator (hUopen n).measurableSet g
    _ ≤ ENNReal.ofReal (σf.real Set.univ) := iSup_le hUn_le

/-- The real part of the transform is integrable against the dual Haar measure. -/
theorem integrable_re_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    Integrable (fun χ => (fourierTransform μ f χ).re) (dualHaar μ) := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  refine ⟨hFc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
  exact lt_of_le_of_lt (lintegral_ofReal_re_fourierTransform_dualHaar_le μ σf hfi hrep)
    ENNReal.ofReal_lt_top

/-- **Integrability of the transform**: for `f` integrable with a Bochner representation,
`𝓕f` is integrable against the dual Haar measure. -/
theorem integrable_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    Integrable (fourierTransform μ f) (dualHaar μ) := by
  rw [show fourierTransform μ f = fun χ => (((fourierTransform μ f χ).re : ℝ) : ℂ) from
    funext (fourierTransform_eq_ofReal_re μ σf hrep)]
  exact (integrable_re_fourierTransform_dualHaar μ σf hfi hrep).ofReal

/-- **The total mass identity, real form**: `∫ (𝓕f).re ∂(dualHaar μ) = σ_f(Ĝ)`. -/
theorem integral_re_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    ∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) = σf.real Set.univ := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hS0 : 0 ≤ σf.real Set.univ := measureReal_nonneg
  have hFint := integrable_re_fourierTransform_dualHaar μ σf hfi hrep
  refine le_antisymm ?_ ?_
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0)
      hFc.aestronglyMeasurable]
    calc (∫⁻ χ, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)).toReal
        ≤ (ENNReal.ofReal (σf.real Set.univ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (lintegral_ofReal_re_fourierTransform_dualHaar_le μ σf hfi hrep)
      _ = σf.real Set.univ := ENNReal.toReal_ofReal hS0
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, hac, has, ha01, hage⟩ := exists_cutoff_integral_ge σf hε
    have hclaimA := integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has
    have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
      (hac.mul hFc).integrable_of_hasCompactSupport has.mul_right
    have hle : ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
        ≤ ∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) := by
      refine integral_mono haF_int hFint fun χ => ?_
      calc a χ * (fourierTransform μ f χ).re
          ≤ 1 * (fourierTransform μ f χ).re :=
            mul_le_mul_of_nonneg_right (ha01 χ).2 (hF0 χ)
        _ = (fourierTransform μ f χ).re := one_mul _
    linarith [hclaimA ▸ hle, hage]

/-- **The total mass identity**: `∫ 𝓕f ∂(dualHaar μ) = σ_f(Ĝ)`. -/
theorem integral_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    ∫ χ, fourierTransform μ f χ ∂(dualHaar μ) = ((σf.real Set.univ : ℝ) : ℂ) := by
  calc ∫ χ, fourierTransform μ f χ ∂(dualHaar μ)
      = ∫ χ, (((fourierTransform μ f χ).re : ℝ) : ℂ) ∂(dualHaar μ) :=
        integral_congr_ae (Eventually.of_forall fun χ =>
          fourierTransform_eq_ofReal_re μ σf hrep χ)
    _ = ((∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) : ℝ) : ℂ) := integral_ofReal
    _ = ((σf.real Set.univ : ℝ) : ℂ) := by
        rw [integral_re_fourierTransform_dualHaar μ σf hfi hrep]

/-- **The tail bound**: outside a suitable compact set of characters, the transform has
arbitrarily small integral. -/
theorem exists_isCompact_setIntegral_re_fourierTransform_compl_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Set (PontryaginDual G), IsCompact Q ∧
      ∫ χ in Qᶜ, (fourierTransform μ f χ).re ∂(dualHaar μ) ≤ ε := by
  obtain ⟨a, hac, has, ha01, hage⟩ := exists_cutoff_integral_ge σf hε
  refine ⟨tsupport a, has, ?_⟩
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hFint := integrable_re_fourierTransform_dualHaar μ σf hfi hrep
  have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
    (hac.mul hFc).integrable_of_hasCompactSupport has.mul_right
  have hQmeas : MeasurableSet (tsupport a) := (isClosed_tsupport a).measurableSet
  have hsplit : (∫ χ in tsupport a, (fourierTransform μ f χ).re ∂(dualHaar μ))
      + ∫ χ in (tsupport a)ᶜ, (fourierTransform μ f χ).re ∂(dualHaar μ)
      = ∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) :=
    integral_add_compl hQmeas hFint
  have h1 : ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
      ≤ ∫ χ in tsupport a, (fourierTransform μ f χ).re ∂(dualHaar μ) := by
    have heq : ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
        = ∫ χ in tsupport a, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun χ hχ => by rw [image_eq_zero_of_notMem_tsupport hχ, zero_mul])).symm
    rw [heq]
    refine setIntegral_mono_on haF_int.integrableOn hFint.integrableOn hQmeas
      fun χ _ => ?_
    calc a χ * (fourierTransform μ f χ).re
        ≤ 1 * (fourierTransform μ f χ).re :=
          mul_le_mul_of_nonneg_right (ha01 χ).2 (hF0 χ)
      _ = (fourierTransform μ f χ).re := one_mul _
  have h2 := integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has
  have h3 := integral_re_fourierTransform_dualHaar μ σf hfi hrep
  linarith [h2 ▸ h1, hage, hsplit, h3]

/-- **The density identity for bounded continuous integrands**:
`∫ χ, v(χ) ⬝ 𝓕f(χ) ∂(dualHaar μ) = ∫ χ, v(χ) ∂σ_f` for every bounded continuous `v`. -/
theorem integral_bddContinuous_mul_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    {v : PontryaginDual G → ℂ} (hvc : Continuous v) {Cv : ℝ} (hvb : ∀ χ, ‖v χ‖ ≤ Cv) :
    ∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ) = ∫ χ, v χ ∂σf := by
  have hCv0 : 0 ≤ Cv := (norm_nonneg (v 1)).trans (hvb 1)
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hFnorm : ∀ χ, ‖fourierTransform μ f χ‖ = (fourierTransform μ f χ).re := fun χ => by
    conv_lhs => rw [fourierTransform_eq_ofReal_re μ σf hrep χ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF0 χ)]
  have hFint := integrable_re_fourierTransform_dualHaar μ σf hfi hrep
  have hI1 : Integrable (fun χ => v χ * fourierTransform μ f χ) (dualHaar μ) :=
    (integrable_fourierTransform_dualHaar μ σf hfi hrep).bdd_mul
      hvc.aestronglyMeasurable (Eventually.of_forall hvb)
  have hI3 : Integrable v σf :=
    (integrable_const Cv).mono' hvc.aestronglyMeasurable (Eventually.of_forall hvb)
  have hS := integral_re_fourierTransform_dualHaar μ σf hfi hrep
  have key : ∀ ε : ℝ, 0 < ε →
      ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ)) - ∫ χ, v χ ∂σf‖
        ≤ ε * (2 * Cv) := by
    intro ε hε
    obtain ⟨a, hac, has, ha01, hage⟩ := exists_cutoff_integral_ge σf hε
    have hclaimA := integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has
    have haC : Continuous fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hac
    have haCs : HasCompactSupport fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
      has.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
      (hac.mul hFc).integrable_of_hasCompactSupport has.mul_right
    have haint : Integrable a σf := hac.integrable_of_hasCompactSupport has
    -- the middle identity for the `C_c` function `a ⬝ v`
    have hmid := integral_cc_mul_fourierTransform_dualHaar μ σf hfi hrep
      (a := fun χ => ((a χ : ℝ) : ℂ) * v χ) (haC.mul hvc) haCs.mul_right
    have hI2 : Integrable (fun χ => ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ)
        (dualHaar μ) :=
      ((haC.mul hvc).mul (continuous_fourierTransform μ hfi)).integrable_of_hasCompactSupport
        haCs.mul_right.mul_right
    have hI4 : Integrable (fun χ => ((a χ : ℝ) : ℂ) * v χ) σf := by
      refine (integrable_const Cv).mono' ((haC.mul hvc).aestronglyMeasurable)
        (Eventually.of_forall fun χ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha01 χ).1]
      calc a χ * ‖v χ‖ ≤ 1 * Cv :=
            mul_le_mul (ha01 χ).2 (hvb χ) (norm_nonneg _) zero_le_one
        _ = Cv := one_mul _
    -- the ν-side tail
    have htail1 : ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ))
        - ∫ χ, ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ ∂(dualHaar μ)‖
        ≤ Cv * ε := by
      rw [← integral_sub hI1 hI2]
      have hdom : Integrable
          (fun χ => Cv * ((fourierTransform μ f χ).re
            - a χ * (fourierTransform μ f χ).re)) (dualHaar μ) :=
        (hFint.sub haF_int).const_mul Cv
      calc ‖∫ χ, (v χ * fourierTransform μ f χ
              - ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ) ∂(dualHaar μ)‖
          ≤ ∫ χ, Cv * ((fourierTransform μ f χ).re
              - a χ * (fourierTransform μ f χ).re) ∂(dualHaar μ) := by
            refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun χ => ?_)
            have hfactor : v χ * fourierTransform μ f χ
                - ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ
                = (1 - ((a χ : ℝ) : ℂ)) * (v χ * fourierTransform μ f χ) := by ring
            rw [hfactor, norm_mul, norm_mul, hFnorm χ]
            have h1a : ‖(1 : ℂ) - ((a χ : ℝ) : ℂ)‖ = 1 - a χ := by
              rw [show (1 : ℂ) - ((a χ : ℝ) : ℂ) = ((1 - a χ : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ha01 χ).2])]
            rw [h1a]
            calc (1 - a χ) * (‖v χ‖ * (fourierTransform μ f χ).re)
                ≤ (1 - a χ) * (Cv * (fourierTransform μ f χ).re) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by linarith [(ha01 χ).2])
                  exact mul_le_mul_of_nonneg_right (hvb χ) (hF0 χ)
              _ = Cv * ((fourierTransform μ f χ).re - a χ * (fourierTransform μ f χ).re) := by
                  ring
        _ = Cv * ((∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ))
              - ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)) := by
            rw [← integral_sub hFint haF_int, ← integral_const_mul]
        _ ≤ Cv * ε := by
            refine mul_le_mul_of_nonneg_left ?_ hCv0
            rw [hS, hclaimA]
            linarith
    -- the σ_f-side tail
    have htail2 : ‖(∫ χ, ((a χ : ℝ) : ℂ) * v χ ∂σf) - ∫ χ, v χ ∂σf‖ ≤ Cv * ε := by
      rw [← integral_sub hI4 hI3]
      have hdom : Integrable (fun χ => Cv * (1 - a χ)) σf :=
        ((integrable_const (1 : ℝ)).sub haint).const_mul Cv
      calc ‖∫ χ, (((a χ : ℝ) : ℂ) * v χ - v χ) ∂σf‖
          ≤ ∫ χ, Cv * (1 - a χ) ∂σf := by
            refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun χ => ?_)
            have hfactor : ((a χ : ℝ) : ℂ) * v χ - v χ
                = -((1 - ((a χ : ℝ) : ℂ)) * v χ) := by ring
            rw [hfactor, norm_neg, norm_mul]
            have h1a : ‖(1 : ℂ) - ((a χ : ℝ) : ℂ)‖ = 1 - a χ := by
              rw [show (1 : ℂ) - ((a χ : ℝ) : ℂ) = ((1 - a χ : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ha01 χ).2])]
            rw [h1a, mul_comm]
            exact mul_le_mul_of_nonneg_right (hvb χ) (by linarith [(ha01 χ).2])
        _ = Cv * ((σf.real Set.univ) - ∫ χ, a χ ∂σf) := by
            have h5 : ∫ χ, Cv * (1 - a χ) ∂σf = Cv * ∫ χ, (1 - a χ) ∂σf :=
              integral_const_mul _ _
            have h6 : ∫ χ, (1 - a χ) ∂σf = (σf.real Set.univ) - ∫ χ, a χ ∂σf := by
              rw [integral_sub (integrable_const 1) haint, integral_const, smul_eq_mul,
                mul_one]
            rw [h5, h6]
        _ ≤ Cv * ε := by
            refine mul_le_mul_of_nonneg_left ?_ hCv0
            linarith
    calc ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ)) - ∫ χ, v χ ∂σf‖
        = ‖((∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ))
              - ∫ χ, ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ ∂(dualHaar μ))
            + ((∫ χ, ((a χ : ℝ) : ℂ) * v χ ∂σf) - ∫ χ, v χ ∂σf)‖ := by
          rw [← hmid]
          congr 1
          ring
      _ ≤ ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ))
              - ∫ χ, ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ ∂(dualHaar μ)‖
            + ‖(∫ χ, ((a χ : ℝ) : ℂ) * v χ ∂σf) - ∫ χ, v χ ∂σf‖ := norm_add_le _ _
      _ ≤ Cv * ε + Cv * ε := add_le_add htail1 htail2
      _ = ε * (2 * Cv) := by ring
  have h0 : ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ)) - ∫ χ, v χ ∂σf‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (2 * Cv + 1) := by positivity
    refine (key _ hδ).trans ?_
    have h3 : ε / (2 * Cv + 1) * (2 * Cv) ≤ ε / (2 * Cv + 1) * (2 * Cv + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [div_mul_cancel₀ ε (by positivity : (2 * Cv + 1 : ℝ) ≠ 0)] at h3
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end TransformIntegrable

/-! ### Fourier inversion -/

section Inversion

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- **Fourier inversion for positive-type functions.**  For a continuous integrable function
of positive type on a locally compact Hausdorff abelian group,

`f x = ∫ χ, χ(x) ⬝ 𝓕f(χ) ∂(dualHaar μ)`. -/
theorem _root_.IsPositiveType.fourier_inversion {f : G → ℂ} (hf : IsPositiveType f)
    (hfc : Continuous f) (hfi : Integrable f μ) (x : G) :
    f x = ∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂(dualHaar μ) := by
  obtain ⟨σf, hfin, hreg, hrep⟩ := hf.exists_bochner_measure μ hfc
  haveI := hfin
  haveI := hreg
  have h := integral_bddContinuous_mul_fourierTransform_dualHaar μ σf hfi hrep
    (v := fun χ : PontryaginDual G => ((χ x : Circle) : ℂ)) (continuous_char_apply x)
    (Cv := 1) (fun χ => by rw [Circle.norm_coe])
  rw [h]
  exact hrep x

/-- Fourier inversion at the identity: `f 1 = ∫ χ, 𝓕f(χ) ∂(dualHaar μ)`. -/
theorem _root_.IsPositiveType.fourier_inversion_one {f : G → ℂ} (hf : IsPositiveType f)
    (hfc : Continuous f) (hfi : Integrable f μ) :
    f 1 = ∫ χ, fourierTransform μ f χ ∂(dualHaar μ) := by
  rw [hf.fourier_inversion μ hfc hfi 1]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  show ((χ (1 : G) : Circle) : ℂ) * fourierTransform μ f χ = fourierTransform μ f χ
  rw [_root_.map_one, Circle.coe_one, one_mul]

end Inversion

/-! ### Normalized positive-type functions with small support -/

section Exports

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

include μ in
/-- **Normalized positive-type `C_c` functions with small support**: for every neighborhood
`U` of `1` in `G` there is a continuous compactly supported function of positive type with
`tsupport f ⊆ U` and `f 1 = 1` (a normalized convolution square of a bump). -/
theorem exists_positiveType_cc_eq_one (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ f : G → ℂ, IsPositiveType f ∧ Continuous f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ f 1 = 1 := by
  -- a symmetric-ish neighborhood `V'` with `V' * V'⁻¹ ⊆ U`
  obtain ⟨V, hVopen, hV1, hVsub⟩ := exists_open_nhds_one_mul_subset hU
  set V' : Set G := V ∩ V⁻¹ with hV'def
  have hV'nhds : V' ∈ nhds (1 : G) :=
    Filter.inter_mem (hVopen.mem_nhds hV1)
      (inv_mem_nhds_one G (hVopen.mem_nhds hV1))
  obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ V' hV'nhds
  set hC : G → ℂ := fun x => ((h x : ℝ) : ℂ) with hhCdef
  have hhCc : Continuous hC := Complex.continuous_ofReal.comp hhc
  have hhCs : HasCompactSupport hC := hhs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hhCsupp : tsupport hC ⊆ V' := by
    refine subset_trans (closure_mono fun x hx => ?_) hhsupp
    simp only [mem_support] at hx ⊢
    exact fun h0 => hx (by rw [hhCdef]; simp [h0])
  set e : G → ℂ := mconv μ hC (mstar hC) with hedef
  have hec : Continuous e := hhCc.mconv μ hhCs hhCc.mstar hhCs.mstar
  have hes : HasCompactSupport e := hhCs.mconv μ hhCs.mstar
  have hpt : IsPositiveType e := isPositiveType_mconv_mstar μ hhCc hhCs
  -- support control
  have hesupp : tsupport e ⊆ U := by
    calc tsupport e ⊆ tsupport hC * tsupport (mstar hC) :=
          tsupport_mconv_subset μ hhCs hhCs.mstar
      _ = tsupport hC * (tsupport hC)⁻¹ := by rw [tsupport_mstar]
      _ ⊆ V' * V'⁻¹ := Set.mul_subset_mul hhCsupp (Set.inv_subset_inv.mpr hhCsupp)
      _ ⊆ V * V := by
          refine Set.mul_subset_mul (Set.inter_subset_left) ?_
          rw [hV'def, Set.inter_inv, inv_inv]
          exact Set.inter_subset_right
      _ ⊆ U := hVsub
  -- normalization
  have he1 : e 1 = ((∫ y, ‖hC y‖ ^ 2 ∂μ : ℝ) : ℂ) := mconv_mstar_self_one μ hC
  have hr : 0 < ∫ y, ‖hC y‖ ^ 2 ∂μ := by
    have hsqeq : (fun y => ‖hC y‖ ^ 2) = fun y => h y ^ 2 := funext fun y => by
      show ‖((h y : ℝ) : ℂ)‖ ^ 2 = h y ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsqeq]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, h x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [show h = fun _ => (0 : ℝ) from funext hcon] at hhint
      simp at hhint
    have hsqc : Continuous fun y => h y ^ 2 := by fun_prop
    have hsqs : HasCompactSupport fun y => h y ^ 2 := by
      refine hhs.mono fun y hy => ?_
      simp only [mem_support] at hy ⊢
      exact fun h0 => hy (by rw [h0]; ring)
    exact integral_pos_of_integrable_nonneg_nonzero (x := x₀) hsqc
      (hsqc.integrable_of_hasCompactSupport hsqs) (fun y => sq_nonneg _)
      (pow_ne_zero 2 hx₀)
  set r : ℝ := ∫ y, ‖hC y‖ ^ 2 ∂μ with hrdef
  refine ⟨r⁻¹ • e, hpt.smul_of_nonneg (inv_nonneg.mpr hr.le), hec.const_smul r⁻¹,
    hes.mono (support_const_smul_subset r⁻¹ e), ?_, ?_⟩
  · exact subset_trans (closure_mono (support_const_smul_subset r⁻¹ e)) hesupp
  · show r⁻¹ • e 1 = 1
    rw [he1, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one]

end Exports

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

/-!
# Injectivity and the inducing property of the double-dual evaluation

For a locally compact Hausdorff abelian group `G`, this file proves two of the three core
facts of Pontryagin duality about the evaluation map
`eval : G → PontryaginDual (PontryaginDual G)`:

* `PontryaginDual.eval_injective_aux`: **characters separate points** — `eval` is injective;
* `PontryaginDual.isInducing_eval_aux`: `eval` is inducing — the topology of `G` is recovered
  from uniform convergence of characters on compact sets of the dual.

Both statements carry no measure-theoretic hypotheses; a regular Haar measure is introduced
inside the proofs (Borel σ-algebras via `borel`, a positive compact set via
`TopologicalSpace.PositiveCompacts`, and `MeasureTheory.Measure.haarMeasure`).

## Proof sketch

*Injectivity.*  Since `eval` is a monoid homomorphism it suffices to show its kernel is
trivial.  If `χ z = 1` for every character `χ` but `z ≠ 1`, pick (via
`exists_positiveType_cc_eq_one`) a continuous compactly supported function `f` of positive
type with `tsupport f ⊆ {z}ᶜ` and `f 1 = 1`.  Fourier inversion represents `f` as an integral
of characters against `𝓕f ⬝ dualHaar μ`; since every character takes the value `1` at `z`,
this forces `f z = f 1 = 1 ≠ 0`, contradicting `z ∉ tsupport f`.

*Inducing.*  By `IsTopologicalGroup.isInducing_iff_nhds_one` it suffices to compare the
neighborhood filters of `1`.  One inequality is the continuity of `eval`.  For the other, fix
`U ∈ 𝓝 (1 : G)` and take `f` of positive type with `tsupport f ⊆ U`, `f 1 = 1`.  The
transform `𝓕f` is nonnegative with total `dualHaar`-integral `1`, and all but `1/4` of this
mass lives on a compact set `Q` of characters
(`exists_isCompact_setIntegral_re_fourierTransform_compl_le`).  If `eval x` lies in the basic
neighborhood `{ω | ∀ χ ∈ Q, ω χ ∈ Circle.centeredArc (1/4)}` of `1` in the double dual
(`PontryaginDual.hasBasis_nhds_one`), then by Fourier inversion
`‖f x - 1‖ ≤ (1/4) ⬝ 1 + 2 ⬝ (1/4) = 3/4`, so `f x ≠ 0` and `x ∈ tsupport f ⊆ U`.
-/


open Filter Function MeasureTheory Real Set Topology

-- The helper section deliberately uses one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used to beta-reduce integrands produced by `integral_congr_ae`.

namespace PontryaginDual

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-! ### Measure-theoretic helpers -/

section HaarHelpers

variable {G}
variable [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

include μ in
/-- If every character of `G` takes the value `1` at `z`, then `z = 1`: otherwise a
positive-type `C_c` function supported in `{z}ᶜ` with `f 1 = 1` would satisfy `f z = f 1 = 1`
by Fourier inversion, contradicting the support constraint. -/
private theorem eq_one_of_forall_char_eq_one {z : G}
    (hχz : ∀ χ : PontryaginDual G, χ z = 1) : z = 1 := by
  by_contra hz1
  have hU : ({z}ᶜ : Set G) ∈ nhds (1 : G) := compl_singleton_mem_nhds (Ne.symm hz1)
  obtain ⟨f, hpt, hfc, hfs, hfsupp, hf1⟩ := exists_positiveType_cc_eq_one μ {z}ᶜ hU
  have hfi : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
  -- Fourier inversion turns the kernel condition into translation invariance at `z`
  have hfz : f z = 1 := by
    calc f z
        = ∫ χ, ((χ z : Circle) : ℂ) * fourierTransform μ f χ ∂(dualHaar μ) :=
          hpt.fourier_inversion μ hfc hfi z
      _ = ∫ χ, fourierTransform μ f χ ∂(dualHaar μ) := by
          refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
          show ((χ z : Circle) : ℂ) * fourierTransform μ f χ = fourierTransform μ f χ
          rw [hχz χ, Circle.coe_one, one_mul]
      _ = f 1 := (hpt.fourier_inversion_one μ hfc hfi).symm
      _ = 1 := hf1
  have hz_mem : z ∈ tsupport f :=
    subset_closure (mem_support.mpr (by rw [hfz]; exact one_ne_zero))
  exact hfsupp hz_mem rfl

end HaarHelpers

/-! ### The two duality theorems -/

/-- **Characters separate points**: the evaluation map into the double dual is injective. -/
theorem eval_injective_aux :
    Injective (eval : G → PontryaginDual (PontryaginDual G)) := by
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  haveI : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  refine (injective_iff_map_eq_one (eval (A := G))).mpr fun z hz => ?_
  refine eq_one_of_forall_char_eq_one (Measure.haarMeasure K₀) fun χ => ?_
  have h := DFunLike.congr_fun hz χ
  simpa using h


end PontryaginDual

end

/-!
A Baire category reduction for MathOverflow 382825. The first step is
point separation by continuous characters. The other steps are the
single-function density statements, split according to the identity
component. In the proof, the admissible nonempty compacta are those
contained in no proper open subgroup.
-/

open Set TopologicalSpace Topology
open Filter
open scoped Topology

-- [step file] the inlined copy of OMA.R_mo_382825_R1.Hyperspace that stood here is provided by the imported reduction module.

-- [step file] the inlined copy of OMA.R_mo_382825_R1 that stood here is provided by the imported reduction module.

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace KroneckerCircle

theorem eq_top_of_closed_preconnected_nontrivial (S : Subgroup Circle)
    (hClosed : IsClosed (S : Set Circle)) (hConn : IsPreconnected (S : Set Circle))
    (hNontrivial : (S : Set Circle).Nontrivial) : S = ⊤ := by
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let φ : UnitAddCircle →+ Additive Circle :=
    { toFun := fun x => Additive.ofMul (AddCircle.toCircle x)
      map_zero' := AddCircle.toCircle_zero
      map_add' := AddCircle.toCircle_add }
  let H := S.toAddSubgroup.comap φ
  have hpre : (H : Set UnitAddCircle) = e ⁻¹' (S : Set Circle) := by
    ext x
    change AddCircle.toCircle x ∈ S ↔ e x ∈ S
    rw [AddCircle.homeomorphCircle_apply one_ne_zero]
  have hHclosed : IsClosed (H : Set UnitAddCircle) := hpre ▸ hClosed.preimage e.continuous
  by_contra hn
  have hND : ¬ Dense (H : Set UnitAddCircle) := by
    intro hd
    have full := hd.closure_eq
    rw [hHclosed.closure_eq] at full
    apply hn
    apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := e.surjective z
    have hx : x ∈ (H : Set UnitAddCircle) := full ▸ mem_univ x
    rwa [hpre] at hx
  rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples] at hND
  push Not at hND
  obtain ⟨x, hx, heq⟩ := hND
  have hHfin : (H : Set UnitAddCircle).Finite := by
    rw [heq]
    exact (addOrderOf_ne_zero_iff.mp hx).finite_zmultiples
  have himage : e '' (H : Set UnitAddCircle) = (S : Set Circle) := by
    rw [hpre, e.surjective.image_preimage]
  exact (hConn.infinite_of_nontrivial hNontrivial) (himage ▸ hHfin.image e)

theorem pow_surj_of_nhds_one {W : Set Circle} (hW : W ∈ 𝓝 (1 : Circle)) :
    ∃ n : ℕ, ∀ z : Circle, ∃ w ∈ W, w ^ n = z := by
  have hp : Circle.exp ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
    Circle.exp.continuous.continuousAt (by simpa using hW)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / r)
  have hnpos : (0 : ℝ) < n := (div_pos Real.pi_pos hr).trans hn
  refine ⟨n, fun z => ⟨Circle.exp (Complex.arg z / n), ?_, ?_⟩⟩
  · apply hb
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hnpos]
    apply (div_lt_iff₀ hnpos).2
    exact (Complex.abs_arg_le_pi z).trans_lt (by
      rw [mul_comm]
      exact (div_lt_iff₀ hr).mp hn)
  · rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hnpos.ne', Circle.exp_arg]

theorem local_on_component {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (χ₀ : G →* Circle) (hc : Continuous χ₀)
    (hn : ∃ g ∈ connectedComponent (1 : G), χ₀ g ≠ 1)
    (V : Set G) (hVo : IsOpen V) (hV : 1 ∈ V) :
    ∃ χ : G →* Circle, Continuous χ ∧
      ∀ u : Circle, ∃ v ∈ V, v ∈ connectedComponent (1 : G) ∧ χ v = u := by
  let C := Subgroup.connectedComponentOfOne G
  let restrict : C →* Circle := χ₀.comp C.subtype
  have hcr : Continuous restrict := hc.comp continuous_subtype_val
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have hconn : IsPreconnected (restrict.range : Set Circle) := by
    have hm : IsPreconnected (χ₀ '' connectedComponent (1 : G)) :=
      isPreconnected_connectedComponent.image χ₀ hc.continuousOn
    convert hm using 1
    ext z
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩, fun ⟨x, hx, hxz⟩ => ⟨⟨x, hx⟩, hxz⟩⟩
  have hnR : (restrict.range : Set Circle).Nontrivial := by
    obtain ⟨g, hg, hng⟩ := hn
    exact ⟨χ₀ g, ⟨⟨g, hg⟩, rfl⟩, 1, one_mem _, hng⟩
  have hRc : IsClosed (restrict.range : Set Circle) := (isCompact_range hcr).isClosed
  have hsurj := MonoidHom.range_eq_top.mp
    (eq_top_of_closed_preconnected_nontrivial restrict.range hRc hconn hnR)
  have hop := restrict.isOpenMap_of_sigmaCompact hsurj hcr
  let W := restrict '' ((↑) ⁻¹' V : Set C)
  have hW : W ∈ 𝓝 (1 : Circle) :=
    (hop _ (hVo.preimage continuous_subtype_val)).mem_nhds ⟨1, hV, map_one restrict⟩
  obtain ⟨n, hpow⟩ := pow_surj_of_nhds_one hW
  refine ⟨(powMonoidHom n).comp χ₀, hc.pow n, fun u => ?_⟩
  obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := hpow u
  exact ⟨v.val, hv, v.property, hw⟩

end KroneckerCircle

namespace KroneckerConnectedDensity

open Set TopologicalSpace Topology
open scoped Pointwise

theorem closest_circle (z : ℂ) (ε : ℝ) (h : |‖z‖ - 1| ≤ ε) :
    ∃ u : Circle, ‖(u : ℂ) - z‖ ≤ ε := by
  by_cases hz : z = 0
  · refine ⟨1, ?_⟩
    simpa [hz, Circle.coe_one] using h
  let u : Circle := ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩
  have huz : (u : ℂ) * (‖z‖ : ℂ) = z :=
    div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  use u
  calc
    ‖(u : ℂ) - z‖ = ‖(u : ℂ) * (1 - (‖z‖ : ℂ))‖ := by rw [mul_sub, mul_one, huz]
    _ = |‖z‖ - 1| := by
      rw [norm_mul, Circle.norm_coe, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ ε := h

theorem connected_density : OMA.R_mo_382825_R1.H2 := by
  classical
  intro G _ _ _ _ _ hcomponent hSep F ε hε
  rw [dense_iff_inter_open]
  intro O hO ⟨K, hKO⟩
  by_cases hbad : ∃ x ∈ (K.val : Set G), ε < |‖F x‖ - 1|
  · exact ⟨K, hKO, Or.inl hbad⟩
  push Not at hbad
  obtain ⟨g, hgC, hg⟩ : ∃ g ∈ connectedComponent (1 : G), g ≠ 1 := by
    by_contra! h
    apply hcomponent
    exact Set.Subset.antisymm (fun x hx => mem_singleton_iff.mpr (h x hx))
      (singleton_subset_iff.mpr mem_connectedComponent)
  obtain ⟨χ₀, hχ₀, hχ₀g⟩ := hSep g hg
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨_, ⟨B, ⟨hBfin, _, hBo⟩, rfl⟩, hKB, hsub⟩ :=
    NonemptyCompacts.isTopologicalBasis.exists_subset_of_mem_open hKO hO'
  have hbig : IsOpen (⋃₀ B) := isOpen_sUnion hBo
  obtain ⟨W, hWo, hKW, hWB⟩ :=
    K.val.isCompact.exists_isOpen_closure_subset (hbig.mem_nhdsSet.mpr hKB.1)
  let N : Set (G × G) :=
    {p | p.1 * p.2 ∈ W ∧ ‖F (p.1 * p.2) - F p.1‖ < ε / 4}
  have hNo : IsOpen N :=
    (hWo.preimage (continuous_fst.mul continuous_snd)).inter
      (isOpen_lt ((F.continuous.comp (continuous_fst.mul continuous_snd)).sub
        (F.continuous.comp continuous_fst)).norm continuous_const)
  have hKN : (K.val : Set G) ×ˢ ({1} : Set G) ⊆ N := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have he : v = 1 := mem_singleton_iff.mp hv
    subst v
    exact ⟨by simpa using hKW hx, by simpa using (show 0 < ε / 4 by positivity)⟩
  obtain ⟨Z, V₁, _, hV₁o, hKZ, hV₁, hZV⟩ :=
    generalized_tube_lemma K.val.isCompact isCompact_singleton hNo hKN
  choose point hpointK hpointU using fun U : B => hKB.2 U.val U.property
  let _ : Finite B := hBfin.to_subtype
  let V₂ : Set G := ⋂ U : B, (fun v : G => point U * v) ⁻¹' U.val
  have hV₂o : IsOpen V₂ :=
    isOpen_iInter_of_finite fun U => (hBo U.val U.property).preimage
      (continuous_const.mul continuous_id)
  have hV₂ : (1 : G) ∈ V₂ := mem_iInter.mpr fun U => by simpa using hpointU U
  let V := V₁ ∩ V₂
  obtain ⟨χ, hχ, hχonto⟩ := KroneckerCircle.local_on_component χ₀ hχ₀
    ⟨g, hgC, hχ₀g⟩ V (hV₁o.inter hV₂o) ⟨hV₁ (mem_singleton 1), hV₂⟩
  let E : Set G := closure W ∩ {z | ‖(χ z : ℂ) - F z‖ ≤ 2 * ε}
  have hE : IsClosed E := isClosed_closure.inter
    (isClosed_le ((continuous_subtype_val.comp hχ).sub F.continuous).norm continuous_const)
  have every (x : G) (hx : x ∈ (K.val : Set G)) :
      ∃ v ∈ V, v ∈ connectedComponent (1 : G) ∧ x * v ∈ E := by
    obtain ⟨u, hu⟩ := closest_circle (F x) ε (hbad x hx)
    obtain ⟨v, hv, hvC, hvχ⟩ := hχonto ((χ x)⁻¹ * u)
    have hvW := hZV (show (x,v) ∈ Z ×ˢ V₁ from ⟨hKZ hx, hv.1⟩)
    have hχeq : χ (x * v) = u := by rw [map_mul, hvχ, ← mul_assoc, mul_inv_cancel, one_mul]
    refine ⟨v, hv, hvC, subset_closure hvW.1, ?_⟩
    change ‖(χ (x * v) : ℂ) - F (x * v)‖ ≤ 2 * ε
    rw [hχeq]
    have hsum : (u : ℂ) - F (x * v) = ((u : ℂ) - F x) + (F x - F (x * v)) := by abel
    rw [hsum]
    apply (norm_add_le _ _).trans
    have hvar : ‖F (x * v) - F x‖ < ε / 4 := hvW.2
    rw [norm_sub_rev (F x)]
    linarith
  have hEne : E.Nonempty := by
    obtain ⟨x,hx⟩ := K.val.nonempty
    obtain ⟨v, _, _, hv⟩ := every x hx
    exact ⟨x * v, hv⟩
  let L : NonemptyCompacts G := ⟨⟨E, hE.isCompact⟩, hEne⟩
  have hL (H : OpenSubgroup G) (hH : (H : Set G) ≠ univ)
      (hLH : (L : Set G) ⊆ H) : False := by
    apply K.property H hH
    intro x hx
    obtain ⟨v, _, hvC, hv⟩ := every x hx
    have hvH : v ∈ H :=
      (show IsClopen (H : Set G) from ⟨H.isClosed, H.isOpen⟩).connectedComponent_subset
        (one_mem H) hvC
    have hmul := H.mul_mem (hLH hv) (H.inv_mem hvH)
    simpa [mul_assoc] using hmul
  let L' : {K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} :=
    ⟨L, hL⟩
  refine ⟨L', hsub ⟨fun z hz => hWB hz.1, ?_⟩, Or.inr ⟨χ, hχ, ?_⟩⟩
  · intro U hU
    let i : B := ⟨U,hU⟩
    obtain ⟨v, hv, _, hvE⟩ := every (point i) (hpointK i)
    exact ⟨point i * v, hvE, mem_iInter.mp hv.2 i⟩
  · exact fun z hz => hz.2.trans_lt (by linarith)

end KroneckerConnectedDensity

open Set Filter Topology TopologicalSpace
open scoped Topology

namespace KroneckerProfinite

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem open_subgroup_within {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ H : OpenSubgroup G, (H : Set G) ⊆ V := by
  obtain ⟨W, hW, h1W, hWV⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hV
  obtain ⟨H, hHW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW h1W
  exact ⟨H, hHW.trans hWV⟩

theorem finite_character_range (χ : G →* Circle) (hχ : Continuous χ) :
    Finite χ.range := by
  have harc : χ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : G) :=
    (Circle.isOpen_centeredArc _).preimage hχ |>.mem_nhds (by
      have hpos : 0 < Real.pi / 2 := by positivity
      change χ 1 ∈ Circle.centeredArc (Real.pi / 2)
      rw [map_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simpa using hpos)
  obtain ⟨H, hH⟩ := open_subgroup_within harc
  have hker : H.toSubgroup ≤ χ.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n hn
    rw [← map_pow]
    exact hH (pow_mem hx n)
  have hko : IsOpen (χ.ker : Set G) := Subgroup.isOpen_mono hker H.isOpen
  let _ : Finite (G ⧸ χ.ker) := Subgroup.quotient_finite_of_isOpen χ.ker hko
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ).toEquiv

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem infinite_exponent_open (H : OpenSubgroup G) (hExp : Monoid.exponent G = 0) :
    Monoid.exponent H = 0 := by
  by_contra hne
  obtain ⟨n, hn, hpow⟩ := Monoid.exponent_ne_zero.mp hne
  let _ : Finite (G ⧸ H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen
  have hindex : 0 < H.toSubgroup.index := Nat.card_pos
  have hprod : 0 < H.toSubgroup.index * n := Nat.mul_pos hindex hn
  obtain ⟨g, hg⟩ := Monoid.exponent_eq_zero_iff_forall.mp hExp _ hprod
  have hm : g ^ H.toSubgroup.index ∈ H.toSubgroup := Subgroup.pow_index_mem H.toSubgroup g
  apply hg
  rw [pow_mul]
  exact congrArg Subtype.val (hpow ⟨_, hm⟩)

theorem large_character_on_open (H : OpenSubgroup G) (hExp : Monoid.exponent G = 0)
    (hSep : ∀ g : G, g ≠ 1 → ∃ χ : G →* Circle, Continuous χ ∧ χ g ≠ 1) (B : ℕ) :
    ∃ χ : G →* Circle, Continuous χ ∧
      B < Nat.card (χ.comp H.toSubgroup.subtype).range := by
  by_contra! h
  have hf := infinite_exponent_open H hExp
  obtain ⟨g, hg⟩ := Monoid.exponent_eq_zero_iff_forall.mp hf B.factorial (Nat.factorial_pos B)
  have hgG : (g.val : G) ^ B.factorial ≠ 1 := fun he => hg (Subtype.ext he)
  obtain ⟨χ, hc, hχ⟩ := hSep ((g.val : G) ^ B.factorial) hgG
  let f := χ.comp H.toSubgroup.subtype
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  have hcf : Continuous f := hc.comp continuous_subtype_val
  let _ : Finite f.range := finite_character_range f hcf
  have hd : Nat.card f.range ∣ B.factorial := Nat.dvd_factorial Nat.card_pos (h χ hc)
  let fg : f.range := ⟨f g, ⟨g, rfl⟩⟩
  have horder : f g ^ Nat.card f.range = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := fg))
  obtain ⟨m, hm⟩ := hd
  apply hχ
  rw [map_pow, hm, pow_mul]
  show (f g ^ Nat.card f.range) ^ m = 1
  rw [horder, one_pow]

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
private theorem exp_generator (S : Subgroup Circle) [Finite S] :
    Subgroup.zpowers (Circle.exp (2 * Real.pi / Nat.card S)) = S := by
  let n := Nat.card S
  have hn : 0 < n := Nat.card_pos
  let _ : NeZero n := ⟨hn.ne'⟩
  let ζ := Circle.exp (2 * Real.pi / n)
  have hcomplex : IsPrimitiveRoot (Circle.coeHom ζ) n := by
    change IsPrimitiveRoot (Complex.exp ((↑(2 * Real.pi / (n : ℝ)) : ℂ) * Complex.I)) n
    convert Complex.isPrimitiveRoot_exp n hn.ne' using 2
    push_cast
    ring
  have hprim : IsPrimitiveRoot ζ n := hcomplex.of_map_of_injective Subtype.val_injective
  let T := (powMonoidHom n : Circle →* Circle).ker
  let enc : T → rootsOfUnity n Circle := fun x =>
    rootsOfUnity.mkOfPowEq x.val (MonoidHom.mem_ker.mp x.property)
  have henc : Function.Injective enc := fun x y h => Subtype.ext <|
    congrArg (fun r : rootsOfUnity n Circle => ((r.val : Circleˣ) : Circle)) h
  let _ : Finite T := Finite.of_injective enc henc
  have hcardT : Nat.card T ≤ n := by
    calc
      Nat.card T ≤ Nat.card (rootsOfUnity n Circle) := Nat.card_le_card_of_injective enc henc
      _ = n := (Nat.card_congr (rootsOfUnityCircleEquiv n).toEquiv).trans
        (Complex.card_rootsOfUnity n)
  have hle : S ≤ T := by
    intro x hx
    let y : S := ⟨x, hx⟩
    exact MonoidHom.mem_ker.mpr <| congrArg Subtype.val (pow_card_eq_one' (x := y))
  have hST : S = T := Subgroup.eq_of_le_of_card_ge hle hcardT
  have hζ : ζ ∈ S := by
    rw [hST]
    exact MonoidHom.mem_ker.mpr hprim.pow_eq_one
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hζ)
  rw [Nat.card_zpowers, ← hprim.eq_orderOf]

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
theorem two_nearby_roots (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (S : Subgroup Circle) [Finite S], B < Nat.card S →
      ∀ u : Circle, ∃ z ∈ S, ∃ a, Subgroup.zpowers a = S ∧
        ‖(z : ℂ) - u‖ < ε ∧ ‖((z * a : Circle) : ℂ) - u‖ < ε := by
  have hN : (fun t : ℝ => (Circle.exp t : ℂ)) ⁻¹' Metric.ball (1 : ℂ) ε ∈ 𝓝 0 :=
    (continuous_subtype_val.comp Circle.exp.continuous).continuousAt (by
      change Metric.ball (1 : ℂ) ε ∈ 𝓝 (Circle.exp 0 : ℂ)
      rw [Circle.exp_zero, Circle.coe_one]
      exact Metric.ball_mem_nhds (1 : ℂ) hε)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * Real.pi / r)
  refine ⟨B, fun S _ hS u => ?_⟩
  let n := Nat.card S
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.card_pos (α := S)
  let d := 2 * Real.pi / (n : ℝ)
  have hdp : 0 < d := by dsimp [d]; positivity
  have hdr : d < r := by
    apply (div_lt_iff₀ hn).2
    rw [mul_comm r]
    exact (div_lt_iff₀ hr).mp (hB.trans (by exact_mod_cast hS))
  let t := Complex.arg u
  let k := ⌊t / d⌋
  let a := Circle.exp d
  have hgen : Subgroup.zpowers a = S := exp_generator S
  let z := a ^ k
  have hz : z ∈ S := hgen ▸ Subgroup.zpow_mem_zpowers a k
  have hlo : (k : ℝ) * d ≤ t := (le_div_iff₀ hdp).mp (Int.floor_le _)
  have hhi : t < ((k : ℝ) + 1) * d := (div_lt_iff₀ hdp).mp (Int.lt_floor_add_one _)
  have near (s : ℝ) (hs : |s - t| < r) : ‖(Circle.exp s : ℂ) - u‖ < ε := by
    have hball := hrN (show s - t ∈ Metric.ball (0 : ℝ) r from by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
    have hu : Circle.exp t = u := Circle.exp_arg u
    have heq : (u : ℂ) * (Circle.exp (s - t) : ℂ) = (Circle.exp s : ℂ) := by
      rw [← hu, ← Circle.coe_mul, ← Circle.exp_add, show t + (s - t) = s by ring]
    rw [← heq, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
    change dist (Circle.exp (s - t) : ℂ) (1 : ℂ) < ε at hball
    rwa [dist_eq_norm] at hball
  refine ⟨z, hz, a, hgen, ?_, ?_⟩
  · rw [show z = Circle.exp ((k : ℝ) * d) by exact (Circle.exp_intCast_mul _ _).symm]
    apply near
    rw [abs_lt]
    constructor <;> nlinarith
  · rw [show z * a = Circle.exp (((k : ℝ) + 1) * d) by
        rw [add_mul, one_mul, Circle.exp_add, Circle.exp_intCast_mul]]
    apply near
    rw [abs_lt]
    constructor <;> nlinarith

end KroneckerProfinite

namespace KroneckerProfiniteDensity

open Set TopologicalSpace Topology
open scoped Pointwise

theorem closest_circle (z : ℂ) (ε : ℝ) (h : |‖z‖ - 1| ≤ ε) :
    ∃ u : Circle, ‖(u : ℂ) - z‖ ≤ ε := by
  by_cases hz : z = 0
  · refine ⟨1, ?_⟩
    simpa [hz, Circle.coe_one] using h
  let u : Circle := ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩
  have huz : (u : ℂ) * (‖z‖ : ℂ) = z :=
    div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  use u
  calc
    ‖(u : ℂ) - z‖ = ‖(u : ℂ) * (1 - (‖z‖ : ℂ))‖ := by rw [mul_sub, mul_one, huz]
    _ = |‖z‖ - 1| := by
      rw [norm_mul, Circle.norm_coe, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ ε := h

theorem totally_disconnected_density : OMA.R_mo_382825_R1.H3 := by
  classical
  intro G _ _ _ _ _ hcomponent hExp hSep F ε hε
  rw [dense_iff_inter_open]
  intro O hO ⟨K, hKO⟩
  by_cases hbad : ∃ x ∈ (K.val : Set G), ε < |‖F x‖ - 1|
  · exact ⟨K, hKO, Or.inl hbad⟩
  push Not at hbad
  let _ : TotallyDisconnectedSpace G := totallyDisconnectedSpace_iff_connectedComponent_one.mpr hcomponent
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨_, ⟨B, ⟨hBfin, _, hBo⟩, rfl⟩, hKB, hsub⟩ :=
    NonemptyCompacts.isTopologicalBasis.exists_subset_of_mem_open hKO hO'
  have hbig : IsOpen (⋃₀ B) := isOpen_sUnion hBo
  obtain ⟨W, hWo, hKW, hWB⟩ :=
    K.val.isCompact.exists_isOpen_closure_subset (hbig.mem_nhdsSet.mpr hKB.1)
  let N : Set (G × G) :=
    {p | p.1 * p.2 ∈ W ∧ ‖F (p.1 * p.2) - F p.1‖ < ε / 4}
  have hNo : IsOpen N :=
    (hWo.preimage (continuous_fst.mul continuous_snd)).inter
      (isOpen_lt ((F.continuous.comp (continuous_fst.mul continuous_snd)).sub
        (F.continuous.comp continuous_fst)).norm continuous_const)
  have hKN : (K.val : Set G) ×ˢ ({1} : Set G) ⊆ N := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have he : v = 1 := mem_singleton_iff.mp hv
    subst v
    exact ⟨by simpa using hKW hx, by simpa using (show 0 < ε / 4 by positivity)⟩
  obtain ⟨Z, V₁, _, hV₁o, hKZ, hV₁, hZV⟩ :=
    generalized_tube_lemma K.val.isCompact isCompact_singleton hNo hKN
  choose point hpointK hpointU using fun U : B => hKB.2 U.val U.property
  let _ : Finite B := hBfin.to_subtype
  let V₂ : Set G := ⋂ U : B, (fun v : G => point U * v) ⁻¹' U.val
  have hV₂o : IsOpen V₂ :=
    isOpen_iInter_of_finite fun U => (hBo U.val U.property).preimage
      (continuous_const.mul continuous_id)
  have hV₂ : (1 : G) ∈ V₂ := mem_iInter.mpr fun U => by simpa using hpointU U
  let V := V₁ ∩ V₂
  obtain ⟨H, hHV⟩ := KroneckerProfinite.open_subgroup_within
    ((hV₁o.inter hV₂o).mem_nhds ⟨hV₁ (mem_singleton 1), hV₂⟩)
  obtain ⟨B₀, hB₀⟩ := KroneckerProfinite.two_nearby_roots (ε / 2) (by positivity)
  obtain ⟨χ, hχ, hlarge⟩ := KroneckerProfinite.large_character_on_open H hExp hSep B₀
  let f := χ.comp H.toSubgroup.subtype
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  let _ : Finite f.range :=
    KroneckerProfinite.finite_character_range f (hχ.comp continuous_subtype_val)
  let E : Set G := closure W ∩ {z | ‖(χ z : ℂ) - F z‖ ≤ 2 * ε}
  have hE : IsClosed E := isClosed_closure.inter
    (isClosed_le ((continuous_subtype_val.comp hχ).sub F.continuous).norm continuous_const)
  have fibers (x : G) (hx : x ∈ (K.val : Set G)) :
      ∃ z ∈ f.range, ∃ a : Circle, Subgroup.zpowers a = f.range ∧
        ∀ v : H, f v = z ∨ f v = z * a → x * (v : G) ∈ E := by
    obtain ⟨u, hu⟩ := closest_circle (F x) ε (hbad x hx)
    obtain ⟨z, hz, a, ha, hzNear, hzaNear⟩ := hB₀ f.range hlarge ((χ x)⁻¹ * u)
    refine ⟨z, hz, a, ha, fun v hv => ?_⟩
    have hNear : ‖(f v : ℂ) - ((χ x)⁻¹ * u : Circle)‖ < ε / 2 := by
      rcases hv with hv | hv
      · rw [hv]
        exact hzNear
      · rw [hv]
        exact hzaNear
    have hvW := hZV (show (x, (v : G)) ∈ Z ×ˢ V₁ from ⟨hKZ hx, (hHV v.property).1⟩)
    have htranslate : ‖(χ (x * (v : G)) : ℂ) - u‖ < ε / 2 := by
      have he : (χ x : ℂ) * (((χ x)⁻¹ * u : Circle) : ℂ) = (u : ℂ) := by
        rw [← Circle.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [map_mul, Circle.coe_mul, ← he, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
      exact hNear
    have hvar : ‖F (x * (v : G)) - F x‖ < ε / 4 := hvW.2
    refine ⟨subset_closure hvW.1, ?_⟩
    change ‖(χ (x * (v : G)) : ℂ) - F (x * (v : G))‖ ≤ 2 * ε
    have he : (χ (x * (v : G)) : ℂ) - F (x * (v : G)) =
        ((χ (x * (v : G)) : ℂ) - u) + ((u : ℂ) - F x) +
          (F x - F (x * (v : G))) := by abel
    rw [he]
    apply (norm_add_le _ _).trans
    have hsum := norm_add_le ((χ (x * (v : G)) : ℂ) - u) ((u : ℂ) - F x)
    rw [norm_sub_rev (F x)]
    linarith
  have every (x : G) (hx : x ∈ (K.val : Set G)) : ∃ v : H, x * (v : G) ∈ E := by
    obtain ⟨z, ⟨v, hv⟩, a, _, hE'⟩ := fibers x hx
    exact ⟨v, hE' v (Or.inl hv)⟩
  obtain ⟨x₀, hx₀⟩ := K.val.nonempty
  have hEne : E.Nonempty := by
    obtain ⟨v, hv⟩ := every x₀ hx₀
    exact ⟨_, hv⟩
  have hgen : H.toSubgroup ≤ Subgroup.closure E := by
    let L := Subgroup.closure E
    obtain ⟨z, hz, a, ha, hpair⟩ := fibers x₀ hx₀
    obtain ⟨v, hv⟩ := hz
    have hza : z * a ∈ f.range := mul_mem (show z ∈ f.range from ⟨v, hv⟩)
      (ha ▸ Subgroup.mem_zpowers a)
    obtain ⟨w, hw⟩ := hza
    have hdiff (q : H) (hq : x₀ * (q : G) ∈ E) : (↑(v⁻¹ * q) : G) ∈ L := by
      have h₁ : x₀ * (v : G) ∈ L := Subgroup.subset_closure (hpair v (Or.inl hv))
      have h₂ : x₀ * (q : G) ∈ L := Subgroup.subset_closure hq
      simpa [mul_assoc] using L.mul_mem (L.inv_mem h₁) h₂
    have hker (q : H) (hq : f q = 1) : (q : G) ∈ L := by
      have he : f (v * q) = z := by rw [map_mul, hv, hq, mul_one]
      simpa using hdiff (v * q) (hpair (v * q) (Or.inl he))
    let t : H := v⁻¹ * w
    have htL : (t : G) ∈ L := hdiff w (hpair w (Or.inr hw))
    have hta : f t = a := by
      change f (v⁻¹ * w) = a
      rw [map_mul, map_inv, hv, hw, ← mul_assoc, inv_mul_cancel, one_mul]
    intro g hg
    let q : H := ⟨g, hg⟩
    have hq : f q ∈ Subgroup.zpowers a := ha.symm ▸ (show f q ∈ f.range from ⟨q, rfl⟩)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hq
    have he : f ((t ^ k)⁻¹ * q) = 1 := by
      rw [map_mul, map_inv, map_zpow, hta, hk, inv_mul_cancel]
    have hmem := L.mul_mem (zpow_mem htL k) (hker _ he)
    simpa [mul_assoc, q] using hmem
  let L : NonemptyCompacts G := ⟨⟨E, hE.isCompact⟩, hEne⟩
  have hL (J : OpenSubgroup G) (hJ : (J : Set G) ≠ univ)
      (hLJ : (L : Set G) ⊆ J) : False := by
    have hsubgroup : Subgroup.closure E ≤ J.toSubgroup :=
      (Subgroup.closure_le (k := E) (K := J.toSubgroup)).2 hLJ
    apply K.property J hJ
    intro x hx
    obtain ⟨v, hv⟩ := every x hx
    have hmul := J.mul_mem (hLJ hv) (J.inv_mem (hsubgroup (hgen v.property)))
    simpa [mul_assoc] using hmul
  let L' : {K : NonemptyCompacts G //
      ∀ J : OpenSubgroup G, (J : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (J : Set G))} :=
    ⟨L, hL⟩
  refine ⟨L', hsub ⟨fun z hz => hWB hz.1, ?_⟩, Or.inr ⟨χ, hχ, ?_⟩⟩
  · intro U hU
    let i : B := ⟨U, hU⟩
    obtain ⟨v, hvE⟩ := every (point i) (hpointK i)
    exact ⟨point i * (v : G), hvE, mem_iInter.mp (hHV v.property).2 i⟩
  · exact fun z hz => hz.2.trans_lt (by linarith)

end KroneckerProfiniteDensity

namespace KroneckerCharacterSeparation

theorem separate : OMA.R_mo_382825_R1.H1 := by
  classical
  intro G _ _ _ _ _ g hg
  by_contra! h
  apply hg
  apply PontryaginDual.eval_injective_aux G
  apply PontryaginDual.ext
  intro χ
  rw [PontryaginDual.eval_apply, PontryaginDual.eval_apply, map_one]
  exact h χ.toMonoidHom χ.continuous

end KroneckerCharacterSeparation

theorem oma_root_main_mo_382825 : type_of% @OMA.S_mo_382825.main :=
  OMA.R_mo_382825_R1.main KroneckerCharacterSeparation.separate
    KroneckerConnectedDensity.connected_density
    KroneckerProfiniteDensity.totally_disconnected_density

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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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

/-- Step H3 is exactly the root proof's own theorem `KroneckerProfiniteDensity.totally_disconnected_density` (the argument it passes to `R1.main`). -/
theorem OMA.solution : OMA.R_mo_382825_R1.H3 :=
  KroneckerProfiniteDensity.totally_disconnected_density
