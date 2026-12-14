import Mathlib

namespace OMA.S_mo_206436

open scoped unitInterval Topology

universe u v

/-- The identifications gluing the two ends of the cylinder to the two poles. -/
inductive SuspensionRel (X : Type u) : (X × I) ⊕ Bool → (X × I) ⊕ Bool → Prop
  | lower (x : X) : SuspensionRel X (Sum.inl (x, 0)) (Sum.inr false)
  | upper (x : X) : SuspensionRel X (Sum.inl (x, 1)) (Sum.inr true)

/-- The double mapping cylinder of the two maps from X to a point. -/
abbrev UnreducedSuspension (X : Type u) := Quot (SuspensionRel X)

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Apply the given map along each cylinder slice and fix the two poles. -/
def suspensionMap (f : C(X, Y)) : C(UnreducedSuspension X, UnreducedSuspension Y) := by
  let cylinderMap : (X × I) ⊕ Bool → (Y × I) ⊕ Bool :=
    Sum.elim (fun p => Sum.inl (f p.1, p.2)) Sum.inr
  have respects : ∀ a b, SuspensionRel X a b →
      SuspensionRel Y (cylinderMap a) (cylinderMap b) := by
    intro a b h
    cases h with
    | lower x => exact SuspensionRel.lower (f x)
    | upper x => exact SuspensionRel.upper (f x)
  exact ⟨Quot.map cylinderMap respects, continuous_quot_map respects
    ((continuous_inl.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)).sumElim
      continuous_inr)⟩

/-- The induced map on path components. -/
def pathComponentMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun _ _ path => ZerothHomotopy.sound (path.map f.continuous))

/-- The induced map on homotopy groups, by postcomposition of based cubes. -/
def homotopyGroupMap (f : C(X, Y)) (n : ℕ) (x : X) : π_ n X x → π_ n Y (f x) := by
  let postcompose (p : GenLoop (Fin n) X x) : GenLoop (Fin n) Y (f x) :=
    ⟨f.comp p.1, fun t ht => congrArg f (GenLoop.boundary p t ht)⟩
  refine Quotient.map postcompose ?_
  intro p q h
  exact ContinuousMap.HomotopicRel.comp_continuousMap h f

/-- Weak homotopy equivalence of unbased spaces. -/
def WeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (pathComponentMap f) ∧
    ∀ (x : X) (n : ℕ), 0 < n → Function.Bijective (homotopyGroupMap f n x)

/--
Jens Reinhold, https://mathoverflow.net/questions/206436

If a continuous map of topological spaces is a weak homotopy equivalence, its
induced map on unreduced suspensions is a weak homotopy equivalence.

The question asks, “Is the statement true if we take the unreduced suspension
instead?” The spaces are unbased and the suspension has the quotient topology
from the disjoint union of the cylinder and its two poles. The two ends are
glued to their respective poles. The poles are retained for the empty space,
as in Lennart Meier’s homotopy pushout of point ← X → point. The induced map
sends [x, t] to [f(x), t] and fixes the poles.

The question’s example of a weak equivalence between totally path-disconnected
spaces uses the weak homotopy convention. The map on path components is
bijective and the induced maps on all positive-degree homotopy groups are
isomorphisms at every source basepoint. Bijectivity of these induced group maps
expresses the isomorphism condition. The question’s separate remark beginning
“If the spaces are connected” leaves the general question unrestricted.

Not stated here: the reduced-suspension example and the connected-space remark
are context for the question about unreduced suspension.

Finite controls used the graphs obtained by subdividing each cylinder interval
at its midpoint. For 0, 1, and 2 discrete points, the computed numbers of path
components and cycle ranks were (2, 0), (1, 0), and (1, 1), as expected for two
points, an interval, and a circle. Every permutation of the input points
induced a graph automorphism fixing the poles.
-/
theorem main : ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)), WeakHomotopyEquivalence f →
    WeakHomotopyEquivalence (suspensionMap f) := by
  sorry

end OMA.S_mo_206436
