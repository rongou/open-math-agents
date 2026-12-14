import Mathlib

/-! # Algorithmic almost equitable partitioning
Source: https://mathoverflow.net/questions/122340

A positive answer for finite unweighted graphs. The executable algorithm
searches the double powerset of the vertex set. It returns exactly all
nontrivial almost equitable partitions, or the empty set if none exist.
Only counts into other cells are constrained; internal degrees are unrestricted.
-/
namespace OMA.S_mo_122340

variable {V : Type*} [Fintype V] [DecidableEq V]

def partitionTest (s : Finset (Finset V)) : Prop :=
  ∅ ∉ s ∧ ∀ v : V, (s.filter (fun c => v ∈ c)).card = 1

instance (s : Finset (Finset V)) : Decidable (partitionTest s) := by
  unfold partitionTest
  infer_instance

def almostEquitable (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset (Finset V)) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ∀ u ∈ c, ∀ v ∈ c,
    (d.filter (G.Adj u)).card = (d.filter (G.Adj v)).card

instance (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset (Finset V)) :
    Decidable (almostEquitable G s) := by
  unfold almostEquitable
  infer_instance

def acceptable (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset (Finset V)) : Prop :=
  2 ≤ s.card ∧ s.card < Fintype.card V ∧ almostEquitable G s

instance (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset (Finset V)) :
    Decidable (acceptable G s) := by
  unfold acceptable
  infer_instance

/-- Finite exhaustive search, with no classical decision oracle. -/
def search (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Finset V)) :=
  ((Finset.univ : Finset V).powerset.powerset).filter
    (fun s => partitionTest s ∧ acceptable G s)

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ s, s ∈ search G ↔
      ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts = s ∧ acceptable G P.parts) ∧
    (search G = ∅ ↔ ¬ ∃ P : Finpartition (Finset.univ : Finset V),
      acceptable G P.parts) := by sorry

end OMA.S_mo_122340
