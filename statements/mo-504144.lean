import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Equiv

/-!
# Finite-type simplicial subcomplexes inducing homology equivalences

Source: https://mathoverflow.net/questions/504144
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

This states Question 2, the extension question for a specified finite-type
simplicial subset. The empty starting subset gives the unconditional
existence question underlying Question 1. We use integral homology and the
source's unrestricted simplicial sets. Finite type counts every simplex in
a given degree, including degenerate simplices. Inclusions may be equal.
-/

namespace OMA.S_mo_504144

open CategoryTheory Opposite
open scoped BigOperators

universe u

/-- The barycentric standard simplex corresponding to a simplex-category object. -/
abbrev BarycentricSimplex (n : SimplexCategory) :=
  ↥(stdSimplex ℝ (Fin (n.len + 1)))

/-- The disjoint union of a standard simplex for each simplex of a simplicial set. -/
abbrev RealizationCarrier (X : SSet.{u}) :=
  Σ n : SimplexCategory, X.obj (op n) × BarycentricSimplex n

/-- Geometric realization identifies a face or degeneracy in the simplicial set
with the pushforward of its barycentric coordinates. -/
inductive Gluing (X : SSet.{u}) : RealizationCarrier X → RealizationCarrier X → Prop where
  | identify {m n : SimplexCategory} (f : m ⟶ n) (x : X.obj (op n))
      (w : BarycentricSimplex m) (v : BarycentricSimplex n)
      (hv : ∀ j : Fin (n.len + 1),
        v.val j = ∑ i : Fin (m.len + 1) with f.toOrderHom i = j, w.val i) :
      Gluing X ⟨m, (X.map f.op x, w)⟩ ⟨n, (x, v)⟩

/-- The disjoint union uses the discrete topology on each set of simplex labels. -/
abbrev realizationCarrierTopology (X : SSet.{u}) : TopologicalSpace (RealizationCarrier X) :=
  letI (n : SimplexCategory) : TopologicalSpace (X.obj (op n)) := ⊥
  inferInstance

/-- The topological geometric realization, with the barycentric quotient topology. -/
def Realization (X : SSet.{u}) : Type u := Quot (Gluing X)

instance (X : SSet.{u}) : TopologicalSpace (Realization X) :=
  TopologicalSpace.coinduced (Quot.mk (Gluing X) : RealizationCarrier X → Realization X)
    (realizationCarrierTopology X)

/-- The realization is homotopy equivalent to a finite CW complex. -/
def HasFiniteCWType (X : SSet.{u}) : Prop :=
  ∃ (T : Type u) (t : TopologicalSpace T),
    letI : TopologicalSpace T := t
    ∃ (_ : T2Space T) (cw : Topology.CWComplex (Set.univ : Set T)),
      letI : Topology.CWComplex (Set.univ : Set T) := cw
      Topology.CWComplex.Finite (Set.univ : Set T) ∧
        Nonempty (ContinuousMap.HomotopyEquiv (Realization X) T)

/-- Finite type means finitely many simplices in each degree. -/
def FiniteType (X : SSet.{u}) : Prop :=
  ∀ n : SimplexCategory, Finite (X.obj (op n))

theorem main :
    ∀ X : SSet.{u}, HasFiniteCWType X →
      ∀ Z : X.Subcomplex, FiniteType (Z : SSet.{u}) →
        ∃ Y : X.Subcomplex, Z ≤ Y ∧ FiniteType (Y : SSet.{u}) ∧
          ∀ n : ℕ, IsIso (SSet.homologyMap Y.ι (ModuleCat.of ℤ (ULift.{u} ℤ)) n) := by
  sorry

end OMA.S_mo_504144
