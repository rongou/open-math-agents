import Mathlib

/-!
# Uniform Embedding into Euclidean Space

Source: https://mathoverflow.net/questions/101412
Credit: @bufoproover

For a locally compact, separable metric space X, the source asks when X
uniformly embeds into Euclidean space. Its explicit sufficiency question is
whether finite uniform covering dimension guarantees such an embedding. The
statement below gives the negative answer acknowledged by the author for
the closed-image formulation.

An embedding here is a bijection from X onto a closed subset Y of ℝⁿ such
that the bijection and its inverse are both uniformly continuous. The
dimension n ranges over the nonnegative integers, with coordinates indexed
by `Fin n`. The ambient metric is the usual Euclidean metric, and Y has the
induced metric.

An open cover is uniform if a single real ε > 0 works at every point:
each open ball of radius ε is contained in some member of the cover.
A cover has order at most m if every choice of m + 1 distinct members has
empty intersection. A refinement is a cover whose members are each
contained in a member of the original cover. The uniform covering
dimension is at most k if every uniform open cover has a uniform open
refinement of order at most k + 1, and it is finite if this holds for
some nonnegative integer k.
-/

namespace OMA.S_mo_101412

def IsUniformOpenCover {X : Type*} [MetricSpace X] (U : Set (Set X)) : Prop :=
  Set.sUnion U = Set.univ ∧
    (∀ A ∈ U, IsOpen A) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∃ A ∈ U, Metric.ball x ε ⊆ A

def CoverOrderLE {X : Type*} (U : Set (Set X)) (m : ℕ) : Prop :=
  ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ U →
    F.card = m + 1 → Set.sInter (F : Set (Set X)) = ∅

def UniformCoveringDimLE (X : Type*) [MetricSpace X] (k : ℕ) : Prop :=
  ∀ U : Set (Set X), IsUniformOpenCover U →
    ∃ V : Set (Set X), IsUniformOpenCover V ∧
      (∀ A ∈ V, ∃ B ∈ U, A ⊆ B) ∧ CoverOrderLE V (k + 1)

theorem main :
    ¬ (∀ (X : Type*) [MetricSpace X] [LocallyCompactSpace X]
      [TopologicalSpace.SeparableSpace X],
      (∃ k : ℕ, UniformCoveringDimLE X k) →
      ∃ (n : ℕ) (Y : Set (EuclideanSpace ℝ (Fin n))),
        IsClosed Y ∧ Nonempty (UniformEquiv X ↥Y)) := by
  sorry

end OMA.S_mo_101412
