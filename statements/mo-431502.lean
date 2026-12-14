import Mathlib

namespace OMA.S_mo_431502

open Set
open scoped Manifold ContDiff unitInterval

abbrev ParamCircle := AddCircle (1 : ℝ)

abbrev Loop (S : Type*) [TopologicalSpace S] := C(ParamCircle, S)

variable {S : Type*} [TopologicalSpace S]

def freeHomotopy (S : Type*) [TopologicalSpace S] : Setoid (Loop S) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

abbrev FreeLoop (S : Type*) [TopologicalSpace S] := Quotient (freeHomotopy S)

def loopClass (a : Loop S) : FreeLoop S := Quotient.mk _ a

noncomputable def basedLoop (a : Loop S) (s : ParamCircle) : Path (a s) (a s) where
  toFun t := a (s + ((t : ℝ) : ParamCircle))
  continuous_toFun :=
    a.continuous.comp (continuous_const.add ((AddCircle.continuous_mk' 1).comp continuous_subtype_val))
  source' := by simp
  target' := by simp [AddCircle.coe_period]

noncomputable def closePath {p : S} (a : Path p p) : Loop S := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f : ℝ → S := fun r => a (projIcc 0 1 zero_le_one r)
  refine ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous ?_ ?_⟩
  · simp [f]
  · exact (a.continuous.comp continuous_projIcc).continuousOn

noncomputable def productClass (a b : Loop S) (s t : ParamCircle) (h : a s = b t) :
    FreeLoop S :=
  loopClass (closePath ((basedLoop a s).trans (h ▸ basedLoop b t)))

variable [ChartedSpace (EuclideanHalfSpace 2) S]

def OrientedCharts (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] :
    Prop :=
  ∀ i j p : S, p ∈ (chartAt (EuclideanHalfSpace 2) i).source →
    p ∈ (chartAt (EuclideanHalfSpace 2) j).source →
    0 < (fderivWithin ℝ
      (extChartAt (𝓡∂ 2) j ∘ (extChartAt (𝓡∂ 2) i).symm)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) i p)).toLinearMap.det

noncomputable def velocity (a : Loop S) (s : ParamCircle) (p : S) :
    EuclideanSpace ℝ (Fin 2) :=
  deriv (fun r : ℝ => extChartAt (𝓡∂ 2) p (a (s + (r : ParamCircle)))) 0

def ImmersedLoop (a : Loop S) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun r : ℝ => a (r : ParamCircle)) ∧
    ∀ s, velocity a s (a s) ≠ 0

def crossingDet (v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 0 * w 1 - v 1 * w 0

def IsFigureEight (a : Loop S) : Prop :=
  ImmersedLoop a ∧ ∃ s t : ParamCircle,
    s ≠ t ∧ a s = a t ∧ crossingDet (velocity a s (a s)) (velocity a t (a s)) ≠ 0 ∧
    ∀ u v : ParamCircle, u ≠ v → a u = a v → (u = s ∧ v = t) ∨ (u = t ∧ v = s)

def intersections (a b : Loop S) : Set (ParamCircle × ParamCircle) :=
  {st | a st.1 = b st.2}

def GenericPair (a b : Loop S) : Prop :=
  ImmersedLoop a ∧ ImmersedLoop b ∧
    range a ⊆ (𝓡∂ 2).interior S ∧ range b ⊆ (𝓡∂ 2).interior S ∧
    ∀ st ∈ intersections a b,
      crossingDet (velocity a st.1 (a st.1)) (velocity b st.2 (a st.1)) ≠ 0 ∧
      (∀ u, a u = a st.1 → u = st.1) ∧ (∀ v, b v = b st.2 → v = st.2)

noncomputable def intersectionTerm (a b : Loop S) (st : intersections a b) :
    FreeLoop S →₀ ℤ := by
  classical
  let p := a st.val.1
  let d := crossingDet (velocity a st.val.1 p) (velocity b st.val.2 p)
  exact Finsupp.single (productClass a b st.val.1 st.val.2 st.property)
    (if 0 < d then 1 else -1)

def GoldmanBracketZero (x y : FreeLoop S) : Prop :=
  ∃ a b : Loop S, loopClass a = x ∧ loopClass b = y ∧ GenericPair a b ∧
    ∃ points : Finset (intersections a b), (∀ st, st ∈ points) ∧
      (∑ st ∈ points, intersectionTerm a b st) = 0

/--
Sumanta, https://mathoverflow.net/questions/431502

On a connected oriented surface, fix a figure-eight representative of a free loop
class with no simple closed representative. Is its Goldman bracket with a second
free loop class zero exactly when the second class has a representative disjoint
from the fixed figure eight?

The opening sentence specifies the connected oriented surface. The surface is
Hausdorff and second countable by the usual manifold convention. The smooth
half-plane charts allow surfaces with or without boundary, and changes between
the chosen charts have positive determinant. The sentence about a self-transverse
immersion of the circle without triple points gives the smooth loop convention
for the figure eight, with one unordered pair of distinct parameters at its
unique transverse double point. A simple closed curve is an embedded circle.
The final question fixes the image of the chosen figure eight and asks for a
representative of the second class. Both classes are of oriented parametrized
loops modulo free homotopy. The bracket is evaluated on generic interior
representatives, by summing the signed based loop products in the free integer
module as in the opening paragraph. Its vanishing is expressed by the existence
of generic representatives with zero sum, using the well-definedness of the
Goldman bracket. The disjointness condition compares the ranges of the two maps.

Controls on a pair of pants used a disk with two attached bands. Enumerating
orders of parallel strands in the bands and counting alternating chord endpoints
gave one self-crossing for ab and two mutual crossings for ab and aab, matching
Chas's Exercises 10 and 11. The latter crossings gave opposite coefficients of
the cyclic word aaabb. The same computation gave an empty sum for ab and the
peripheral loop a, which had disjoint representatives in the diagram.
https://doi.org/10.1090/conm/639/12823

Not stated here: the open-ended question of how far simplicity can be relaxed.
-/
theorem main : ∀ (S : Type*) [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (orientation : OrientedCharts S)
    (α : Loop S) (y : FreeLoop S) (figureEight : IsFigureEight α)
    (noSimple : ¬ ∃ γ : Loop S, loopClass γ = loopClass α ∧ Topology.IsEmbedding γ),
    GoldmanBracketZero (loopClass α) y ↔
      ∃ β : Loop S, loopClass β = y ∧ Disjoint (range β) (range α) := by
  sorry

end OMA.S_mo_431502
