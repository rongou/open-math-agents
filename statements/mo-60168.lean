import Mathlib

namespace OMA.S_mo_60168

open scoped Manifold ContDiff

abbrev RealCoords (n : ℕ) := Fin n → ℝ

/-- Semialgebraic sets are the finite Boolean combinations of real polynomial
zero sets and strict positivity sets. -/
inductive IsSemialgebraic (ι : Type*) : Set (ι → ℝ) → Prop
  | zero (p : MvPolynomial ι ℝ) : IsSemialgebraic ι {x | p.eval x = 0}
  | positive (p : MvPolynomial ι ℝ) : IsSemialgebraic ι {x | 0 < p.eval x}
  | compl {s : Set (ι → ℝ)} :
      IsSemialgebraic ι s → IsSemialgebraic ι sᶜ
  | inter {s t : Set (ι → ℝ)} :
      IsSemialgebraic ι s → IsSemialgebraic ι t → IsSemialgebraic ι (s ∩ t)

/-- The graph of the action in the Euclidean realizations of the group and manifold.
The coordinates are indexed by the disjoint union of the three coordinate blocks. -/
def actionGraph {G M : Type*} [SMul G M] {a b : ℕ}
    (embedG : G → RealCoords a) (embedM : M → RealCoords b) :
    Set (((Fin a ⊕ Fin b) ⊕ Fin b) → ℝ) :=
  Set.range fun p : G × M =>
    Sum.elim (Sum.elim (embedG p.1) (embedM p.2)) (embedM (p.1 • p.2))

/-- The subtype, with its inherited topology, admits a smooth manifold
structure for which its inclusion is an immersion. -/
def IsSmoothEmbeddedSubmanifold {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (RealCoords m) M] (s : Set M) : Prop :=
  ∃ (d : ℕ) (charts : ChartedSpace (RealCoords d) s),
    letI := charts
    IsManifold 𝓘(ℝ, RealCoords d) ∞ s ∧
      Manifold.IsImmersion 𝓘(ℝ, RealCoords d) 𝓘(ℝ, RealCoords m) ∞
        (Subtype.val : s → M)

/--
Bart, Orbits of semi-algebraic actions.
https://mathoverflow.net/questions/60168/orbits-of-semi-algebraic-actions

Every orbit of a smooth action of a real Lie group on a smooth manifold is
a smooth embedded submanifold if the graph of the action is semialgebraic.

The sentence introducing the smooth action of a Lie group on a smooth manifold
is read with the usual finite-dimensional, Hausdorff, second-countable,
boundaryless real manifold conventions. The specified C-infinity regularity
is encoded by ∞. The parenthetical definition of semialgebraicity by the graph
uses smooth embedded realizations of G and M in finite-dimensional real
coordinate spaces. These realize the ambient real coordinates for the graph,
as in Definition 5 and Theorem 17 of
https://eprints.whiterose.ac.uk/id/eprint/125925/1/Mfd_st_JMP_submission9.pdf#page=11
which restates Gibson's Theorem B4. The question specifies that a smooth
submanifold is embedded. The subtype therefore has the inherited topology,
and its inclusion is required to be a smooth immersion.

Not stated here: The questions about references and whether the result is
well known or trivial are bibliographic or matters of judgment.

Controls used exact rational arithmetic on the integer grid from -4 to 4.
For positive scaling on the real line, 729 triples compared graph membership
with the polynomial conditions, and 81 point pairs compared orbit membership
with the two open rays and the fixed origin. For planar rotations, 6561 point
pairs compared orbit membership with equality of squared radii, yielding the
circles and the fixed origin.
-/
theorem main :
    ∀ {g m a b : ℕ} {G M : Type*}
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace (RealCoords g) G]
      [LieGroup 𝓘(ℝ, RealCoords g) ∞ G]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (RealCoords m) M] [IsManifold 𝓘(ℝ, RealCoords m) ∞ M]
      [MulAction G M]
      (embedG : G → RealCoords a) (embedM : M → RealCoords b)
      (hG : Topology.IsEmbedding embedG)
      (hM : Topology.IsEmbedding embedM)
      (hsG : Manifold.IsImmersion 𝓘(ℝ, RealCoords g) 𝓘(ℝ, RealCoords a) ∞ embedG)
      (hsM : Manifold.IsImmersion 𝓘(ℝ, RealCoords m) 𝓘(ℝ, RealCoords b) ∞ embedM)
      (hSmooth : ContMDiff (𝓘(ℝ, RealCoords g).prod 𝓘(ℝ, RealCoords m))
        𝓘(ℝ, RealCoords m) ∞ (fun p : G × M => p.1 • p.2))
      (hGraph : IsSemialgebraic _ (actionGraph embedG embedM)),
      ∀ x : M, IsSmoothEmbeddedSubmanifold (m := m) (MulAction.orbit G x) := by
  sorry

end OMA.S_mo_60168
