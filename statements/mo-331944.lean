import Mathlib

/-!
# Degree distributions of primary and secondary minimum spanning trees

Source: https://mathoverflow.net/questions/331944
Question by Manfred Weis. Lean formalization by @masmt555.

For fixed finite order, a degree distribution is the degree of a uniformly sampled
vertex. Averaging its mass function over the random edge weights also covers the
empirical reading by a one-point probability space. The question specifies no
limit in the number of vertices. We compare only nonempty degree classes: an empty
class cannot supply a uniformly sampled vertex. The second probability law permits
conditioning on the class being nonempty, while the first law can describe either
the original or the conditioned primary tree. The conclusion holds for arbitrary
such laws, including dependent edge weights, and for any choice of secondary MST.
-/

namespace OMA.S_mo_331944

open MeasureTheory
open scoped BigOperators

noncomputable def degreeClass {V : Type*} [Fintype V] (T : SimpleGraph V) (k : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => T.degree v = k

noncomputable def degreeMass {V : Type*} [Fintype V] (T : SimpleGraph V) (k : ℕ) : ℝ :=
  ((degreeClass T k).card : ℝ) / Fintype.card V

noncomputable def treeCost {V : Type*} [Fintype V] (w : V → V → ℝ)
    (T : SimpleGraph V) : ℝ := by
  classical
  exact (∑ u, ∑ v, if T.Adj u v then w u v else 0) / 2

def IsMinimumTree {V : Type*} [Fintype V] (w : V → V → ℝ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ S : SimpleGraph V, S.IsTree → treeCost w T ≤ treeCost w S

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n k : ℕ)
    (w : Ω → Fin n → Fin n → ℝ)
    (hw : ∀ ω i j, w ω i j = w ω j i)
    (T : Ω → SimpleGraph (Fin n))
    (hT : ∀ ω, IsMinimumTree (w ω) (T ω) ∧
      ∀ H, IsMinimumTree (w ω) H → H = T ω)
    (S : (ω : Ω) → SimpleGraph ↥(degreeClass (T ω) k))
    (hS : ∀ᵐ ω ∂ν, (degreeClass (T ω) k).Nonempty ∧
      IsMinimumTree (fun u v => w ω u.val v.val) (S ω))
    (hμ : ∀ j, AEStronglyMeasurable (fun ω => degreeMass (T ω) j) μ)
    (hν : ∀ j, AEStronglyMeasurable (fun ω => degreeMass (S ω) j) ν),
    (∀ j : ℕ, (∫ ω, degreeMass (T ω) j ∂μ) = ∫ ω, degreeMass (S ω) j ∂ν) ↔
      n ≤ 2 := by
  sorry

end OMA.S_mo_331944
