import Mathlib

/-!
How do we even define Banach manifolds with corners?

Source: https://mathoverflow.net/questions/262957
Credit: @harryxo

The question permits different real Banach models and finitely many independent
continuous linear inequalities in different charts. It asks about the size of
the models and the existence of a maximal compatible atlas.

Formalization notes:
* A partial equivalence represents a chart on a set. Its target is relatively
  open in the model quadrant, which is defined by the nonnegativity of the
  given independent functionals. The chart has two total extensions whose
  values outside the chart domain and image do not affect compatibility.
* Compatibility means that each overlap is relatively open in its chart
  quadrant and that the transition maps in both directions are C^k on the
  respective overlaps.
* For any nonempty chart, the model type is small in the universe of the
  charted set. Thus the model can be represented on a type in that universe
  even if the original model is allowed to live in a larger universe.
* Within any model universe, every covering compatible atlas extends to a
  unique maximal compatible atlas. A disproof would contradict the size bound
  on a nonempty chart or the maximal extension property.
-/

open Set

universe u v

namespace OMA.S_mo_262957

def OpenIn {E : Type*} [TopologicalSpace E] (Q S : Set E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ S = Q ∩ U

structure Chart (X : Type u) where
  E : Type v
  [normed : NormedAddCommGroup E]
  [vector : NormedSpace ℝ E]
  [complete : CompleteSpace E]
  n : ℕ
  constraint : Fin n → E →L[ℝ] ℝ
  independent : LinearIndependent ℝ constraint
  coordinates : PartialEquiv X E
  targetOpen : OpenIn {x | ∀ i, 0 ≤ constraint i x} coordinates.target

instance {X : Type u} (c : Chart.{u,v} X) : NormedAddCommGroup c.E := c.normed
instance {X : Type u} (c : Chart.{u,v} X) : NormedSpace ℝ c.E := c.vector
instance {X : Type u} (c : Chart.{u,v} X) : CompleteSpace c.E := c.complete

def quadrant {X : Type u} (c : Chart.{u,v} X) : Set c.E :=
  {x | ∀ i, 0 ≤ c.constraint i x}

def overlap {X : Type u} (c d : Chart.{u,v} X) : Set c.E :=
  c.coordinates.target ∩ c.coordinates.symm ⁻¹' d.coordinates.source

def transition {X : Type u} (c d : Chart.{u,v} X) (x : c.E) : d.E :=
  d.coordinates (c.coordinates.symm x)

def directedCompatible {X : Type u} (k : ℕ) (c d : Chart.{u,v} X) : Prop :=
  OpenIn (quadrant c) (overlap c d) ∧ ContDiffOn ℝ k (transition c d) (overlap c d)

def Compatible {X : Type u} (k : ℕ) (c d : Chart.{u,v} X) : Prop :=
  directedCompatible k c d ∧ directedCompatible k d c

def IsAtlas {X : Type u} (k : ℕ) (A : Set (Chart.{u,v} X)) : Prop :=
  (∀ x : X, ∃ c ∈ A, x ∈ c.coordinates.source) ∧
    ∀ c ∈ A, ∀ d ∈ A, Compatible k c d

theorem main : ∀ X : Type u,
    (∀ c : Chart.{u,v} X, c.coordinates.source.Nonempty → Small.{u} c.E) ∧
    (∀ (k : ℕ) (A : Set (Chart.{u,v} X)), IsAtlas k A →
      ∃! B : Set (Chart.{u,v} X), IsAtlas k B ∧ A ⊆ B ∧
        ∀ D : Set (Chart.{u,v} X), IsAtlas k D → B ⊆ D → D = B) := by
  sorry

end OMA.S_mo_262957
