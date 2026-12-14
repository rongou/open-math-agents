import Mathlib

/-!
# Strong operator convergence of support in non-commutative Lᵖ spaces

Source: https://mathoverflow.net/questions/331652
Credit: @bufoproover

Let M be a von Neumann algebra with normal faithful semifinite trace τ, and
let Lᵖ(M) be the associated noncommutative Lᵖ space. Suppose x ≥ 0 belongs to
Lᵖ(M) and 0 ≤ xₙ ≤ x, with xₙ converging to x in measure. Do the supports of
xₙ converge to the support of x in the strong operator topology, the weak
operator topology, or the σ-strong topology? The statement asserts convergence
in all three topologies.

The sequence is indexed by ℕ starting at zero, and the exponent ranges over
0 < p ≤ ∞, with L∞(M) = M. The algebra acts on an arbitrary complex Hilbert
space. Positive operators are represented as densely defined positive
self-adjoint operators. Affiliation is expressed by membership of the bounded
resolvent (1 + x)⁻¹ in M. A domain is τ-measurable if it contains the ranges
of projections in M with arbitrarily small complement trace. For finite p,
the trace of xᵖ is the supremum of the traces of min(x, k + 1)ᵖ over k ∈ ℕ,
computed by continuous functional calculus on the resolvent. At p = ∞ the
operator domain is the whole Hilbert space.

Domination means that the quadratic form of x − xₙ is nonnegative on the
common operator domain, equivalently that the closed difference in the
τ-measurable operator algebra is positive. Convergence in measure uses the
global τ-measure topology: for every positive norm and trace tolerance,
eventually there is a projection in M with complement trace at most the
trace tolerance, with range in both domains, on which the difference has
operator norm at most the norm tolerance. The support is the orthogonal
projection onto the closure of the range. For σ-strong convergence, the
sum of squared norms of the differences applied to a square-summable
sequence of vectors must tend to zero for every such sequence.
-/

namespace OMA.S_mo_331652

open Filter
open scoped BigOperators ENNReal NNReal Topology

abbrev BoundedOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H

abbrev PartialOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  LinearPMap (RingHom.id ℂ) H H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def positiveCone (M : VonNeumannAlgebra H) : Set (BoundedOp H) :=
  {a | a ∈ M.toStarSubalgebra ∧ 0 ≤ a}

def IsNormalFaithfulSemifiniteTrace
    (M : VonNeumannAlgebra H) (τ : BoundedOp H → ℝ≥0∞) : Prop :=
  τ 0 = 0 ∧
  (∀ a ∈ positiveCone M, ∀ b ∈ positiveCone M, τ (a + b) = τ a + τ b) ∧
  (∀ a ∈ positiveCone M, ∀ t : ℝ≥0,
    τ (((t : ℝ) : ℂ) • a) = (t : ℝ≥0∞) * τ a) ∧
  (∀ a ∈ M.toStarSubalgebra, τ (star a * a) = τ (a * star a)) ∧
  (∀ a ∈ positiveCone M, τ a = 0 → a = 0) ∧
  (∀ S : Set (BoundedOp H), S.Nonempty → S ⊆ positiveCone M →
    DirectedOn (· ≤ ·) S →
    ∀ a ∈ positiveCone M, IsLUB S a → τ a = sSup (τ '' S)) ∧
  (∀ a ∈ positiveCone M,
    τ a = sSup (τ '' {b : BoundedOp H | b ∈ positiveCone M ∧ b ≤ a ∧ τ b < ⊤}))

def IsOneResolvent (x : PartialOp H) (r : BoundedOp H) : Prop :=
  ∀ v : H, ∃ hv : r v ∈ x.domain, x.toFun ⟨r v, hv⟩ + r v = v

def IsPositiveMeasurable
    (M : VonNeumannAlgebra H) (τ : BoundedOp H → ℝ≥0∞)
    (x : PartialOp H) : Prop :=
  Dense (x.domain : Set H) ∧ LinearPMap.adjoint x = x ∧
  (∀ v : x.domain, 0 ≤ (inner ℂ (v : H) (x.toFun v)).re) ∧
  (∃ r ∈ M.toStarSubalgebra, IsOneResolvent x r) ∧
  (∀ δ : ℝ, 0 < δ →
    ∃ e ∈ M.toStarSubalgebra, IsStarProjection e ∧
      τ (1 - e) ≤ ENNReal.ofReal δ ∧ ∀ v : H, e v ∈ x.domain)

def InPositiveLp
    (M : VonNeumannAlgebra H) (τ : BoundedOp H → ℝ≥0∞)
    (p : ℝ≥0∞) (x : PartialOp H) : Prop :=
  IsPositiveMeasurable M τ x ∧
  ((p = ⊤ ∧ x.domain = ⊤) ∨
    (p < ⊤ ∧ ∃ r ∈ M.toStarSubalgebra, IsOneResolvent x r ∧
      (⨆ k : ℕ, τ (cfc (fun t : ℝ =>
        Real.rpow (max 0 ((max t (1 / ((k : ℝ) + 1)))⁻¹ - 1)) p.toReal) r)) < ⊤))

def DominatedBy (y x : PartialOp H) : Prop :=
  ∀ (v : H) (hy : v ∈ y.domain) (hx : v ∈ x.domain),
    0 ≤ (inner ℂ v (x.toFun ⟨v, hx⟩ - y.toFun ⟨v, hy⟩)).re

def TendstoInTraceMeasure
    (M : VonNeumannAlgebra H) (τ : BoundedOp H → ℝ≥0∞)
    (xn : ℕ → PartialOp H) (x : PartialOp H) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n in atTop,
    ∃ e ∈ M.toStarSubalgebra, IsStarProjection e ∧
      τ (1 - e) ≤ ENNReal.ofReal δ ∧
      ∀ v : H, ∃ (hn : e v ∈ (xn n).domain) (hx : e v ∈ x.domain),
        ‖(xn n).toFun ⟨e v, hn⟩ - x.toFun ⟨e v, hx⟩‖ ≤ ε * ‖v‖

noncomputable def supportProjection (x : PartialOp H) : BoundedOp H := by
  let R : Submodule ℂ H := LinearMap.range x.toFun
  letI : CompleteSpace ↥(R.topologicalClosure) :=
    (Submodule.isClosed_topologicalClosure R).completeSpace_coe
  exact R.topologicalClosure.starProjection

def TendstoSigmaStrong (a : ℕ → BoundedOp H) (b : BoundedOp H) : Prop :=
  ∀ ξ : ℕ → H, Summable (fun j => ‖ξ j‖ ^ (2 : ℕ)) →
    Tendsto (fun n => ∑' j : ℕ, ‖(a n - b) (ξ j)‖ ^ (2 : ℕ))
      atTop (𝓝 (0 : ℝ))

theorem main :
    ∀ (M : VonNeumannAlgebra H) (τ : BoundedOp H → ℝ≥0∞)
      (p : ℝ≥0∞) (x : PartialOp H) (xn : ℕ → PartialOp H),
      IsNormalFaithfulSemifiniteTrace M τ →
      0 < p →
      InPositiveLp M τ p x →
      (∀ n, IsPositiveMeasurable M τ (xn n) ∧ DominatedBy (xn n) x) →
      TendstoInTraceMeasure M τ xn x →
      let s := supportProjection x
      let sn := fun n => supportProjection (xn n)
      let toSOT := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
      Tendsto (fun n => toSOT (sn n)) atTop (𝓝 (toSOT s)) ∧
      Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (sn n)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM s)) ∧
      TendstoSigmaStrong sn s := by
  sorry

end OMA.S_mo_331652
