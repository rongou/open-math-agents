import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Rat.Cast.Order

/-!
# Exact uniform mean of the caterpillar deletion distance of a free tree

Source: https://mathoverflow.net/questions/432230
Credit: @davidNbreslauer

The source samples uniformly from isomorphism classes of unrooted trees on n vertices
and also asks for the mean conditional on positive distance. An induced subtree is a
caterpillar when it has a simple path containing or adjacent to every retained vertex.
This includes singleton paths, isolated one-vertex trees, and two-vertex trees.
`FreeTree n` is the orbit type under all relabellings of `Fin n`.

The right side is an explicit sum over labelled trees with automorphism weights. It uses
a different expression for the deletion statistic: maximize the sum of the degrees on
a simple spine, plus two minus the number of spine vertices, then subtract from n.
The Boolean flag selects the ordinary mean or the mean restricted to positive distance.
When no positive-distance tree exists, rational division totalizes the empty conditional
average to zero, matching the small rows in the source's table. The proposed equality
applies to each positive n and weights every unlabelled shape equally.
-/

namespace OMA.S_mo_432230
open SimpleGraph
variable {V : Type*} [Fintype V]

/-- All vertices on a walk or adjacent to a vertex of that walk. -/
noncomputable def spineNeighborhood {G : SimpleGraph V} {a b : V} (p : G.Walk a b) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∈ p.support ∨ ∃ u ∈ p.support, G.Adj u v

/-- An induced tree on the retained vertices equipped with a dominating simple spine.
An ambient walk contained in the retained set uses only edges of the induced graph. -/
def IsCaterpillarSet (G : SimpleGraph V) (s : Finset V) : Prop :=
  (G.induce (s : Set V)).IsTree ∧ ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧
    (∀ v ∈ p.support, v ∈ s) ∧ s ⊆ spineNeighborhood p

/-- Number of vertices removed to retain a largest induced caterpillar. -/
noncomputable def caterpillarDistance (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card V - ((Finset.univ : Finset (Finset V)).filter (IsCaterpillarSet G)).sup Finset.card

/-- Number of vertices outside a largest closed neighborhood of a simple path. -/
noncomputable def pathFormula (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card V - ((Finset.univ : Finset (Finset V)).filter fun s =>
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ s = spineNeighborhood p).sup Finset.card

/-- Degree score of a spine support. The natural subtraction also handles a singleton tree. -/
noncomputable def pathWeight (G : SimpleGraph V) (s : Finset V) : ℕ := by
  classical
  exact (2 + ∑ v ∈ s, G.degree v) - s.card

/-- Number of deletions obtained by maximizing the degree score of a simple path. -/
noncomputable def weightedPathFormula (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card V - ((Finset.univ : Finset (Finset V)).filter fun s =>
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ s = p.support.toFinset).sup (pathWeight G)

end OMA.S_mo_432230

namespace OMA.S_mo_432230
open SimpleGraph MulAction

abbrev LabelledTree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

/-- A relabelling applies the inverse permutation to both endpoints of the adjacency test. -/
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) : LabelledTree n :=
  ⟨T.val.comap σ.symm, (SimpleGraph.Iso.comap σ.symm T.val).isTree_iff.mpr T.property⟩

instance treeAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (LabelledTree n) where
  smul := relabel
  one_smul _ := by apply Subtype.ext; rfl
  mul_smul _ _ _ := by apply Subtype.ext; rfl

abbrev FreeTree (n : ℕ) := orbitRel.Quotient (Equiv.Perm (Fin n)) (LabelledTree n)

noncomputable def deletion {n : ℕ} (t : FreeTree n) : ℕ := caterpillarDistance t.out.val

noncomputable def automorphisms {n : ℕ} (T : LabelledTree n) : ℕ := Nat.card (stabilizer (Equiv.Perm (Fin n)) T)

noncomputable def freeMean (n : ℕ) (positiveOnly : Bool) : ℚ := by
  classical
  letI : Fintype (FreeTree n) := Fintype.ofFinite _
  let eligible := (Finset.univ : Finset (FreeTree n)).filter fun t => positiveOnly = false ∨ 0 < deletion t
  exact (∑ t ∈ eligible, (deletion t : ℚ)) / eligible.card

noncomputable def weightedMean (n : ℕ) (positiveOnly : Bool) : ℚ := by
  classical
  letI : Fintype (LabelledTree n) := Fintype.ofFinite _
  let eligible := (Finset.univ : Finset (LabelledTree n)).filter fun T => positiveOnly = false ∨ 0 < weightedPathFormula T.val
  exact (∑ T ∈ eligible, (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ)) /
    (∑ T ∈ eligible, (automorphisms T : ℚ))

end OMA.S_mo_432230

namespace OMA.S_mo_432230

theorem main : ∀ n : ℕ, 0 < n → ∀ positiveOnly : Bool,
    freeMean n positiveOnly = weightedMean n positiveOnly := by
  sorry

end OMA.S_mo_432230
