import Mathlib

/-!
# Integration on Compact Semirings (MO 152632)

Formalizes the clopen-partition Riemann-type integral of a function `f : X → G`
with respect to a finitely additive `G`-valued measure `μ` on the clopen sets
of a compact space `X`, as defined in MathOverflow 152632.

We prove that when `G` is a discrete (hence finite, since compact) commutative
semiring, every continuous function `f : X → G` is integrable with respect to
every `G`-valued clopen measure `μ` on any compact space `X`.
-/

namespace OMA.S_mo_152632

/-- A finite clopen partition of a topological space `X`. -/
structure ClopenPartition (X : Type*) [TopologicalSpace X] where
  n : ℕ
  sets : Fin n → Set X
  isClopen : ∀ i, IsClopen (sets i)
  pairwiseDisjoint : Pairwise (fun i j => Disjoint (sets i) (sets j))
  iUnion_eq_univ : (⋃ i, sets i) = Set.univ

/-- Clopen partition `D` refines clopen partition `C` if every piece of `D`
    is contained in some piece of `C`. -/
def Refines {X : Type*} [TopologicalSpace X] (D C : ClopenPartition X) : Prop :=
  ∀ j, ∃ i, D.sets j ⊆ C.sets i

/-- A finitely additive `G`-valued measure on the clopen sets of `X`. -/
structure ClopenMeasure (X G : Type*) [TopologicalSpace X] [CommSemiring G] where
  toFun : Set X → G
  map_empty : toFun ∅ = 0
  map_union : ∀ A B, IsClopen A → IsClopen B → Disjoint A B →
    toFun (A ∪ B) = toFun A + toFun B

/-- `L` is the clopen-partition integral of `f : X → G` with respect to `μ`,
    following the exact definition in MathOverflow 152632. -/
def HasClopenIntegral {X G : Type*} [TopologicalSpace X] [CommSemiring G]
    [TopologicalSpace G] (μ : ClopenMeasure X G) (f : X → G) (L : G) : Prop :=
  ∀ U ∈ nhds L, ∃ C : ClopenPartition X,
    ∀ D : ClopenPartition X, Refines D C →
      ∀ x : Fin D.n → X, (∀ j, x j ∈ D.sets j) →
        (∑ j : Fin D.n, μ.toFun (D.sets j) * f (x j)) ∈ U

/-- Every continuous function from a compact space `X` into a compact discrete
    commutative semiring `G` is integrable with respect to every `G`-valued
    finitely additive clopen measure on `X`. -/
theorem main :
    ∀ (X G : Type) [TopologicalSpace X] [CompactSpace X]
      [CommSemiring G] [TopologicalSpace G] [DiscreteTopology G] [CompactSpace G]
      (μ : ClopenMeasure X G) (f : X → G),
      Continuous f → ∃ L : G, HasClopenIntegral μ f L := by
  sorry

end OMA.S_mo_152632
