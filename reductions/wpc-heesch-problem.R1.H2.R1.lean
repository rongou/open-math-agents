-- Credit: @MBimrose
/-
Reduction of `wpc-heesch-problem.R1.H2` (the convex Heesch bound, Heesch's problem).

Isolates the open content of H2 into two statements that anyone can attack separately:

Justification (for the reviewer). `H2` adds only one hypothesis beyond the target's: the frontier of
`S` is polygonal (`∃ L, finite, proper affine subspaces, frontier S ⊆ ⋃ L`). `H1` — that this
hypothesis is automatic for a convex figure with a first corona — is **proved** in
`proofs/wpc-heesch-problem.R1.H2.R1.H1.lean` (sorry-free, kernel-checked, independently re-checked by
a worker outside this lane: exit 0, axioms ⊆ {propext, Classical.choice, Quot.sound}, sha256
f3c53980d83fa6d0c8bb91ddd2a37a6aab1b0b011aa4d76dd75d720a0a30e1bc). `main : H1 → H2 →
OMA.R_wpc_heesch_problem_R1.H2` produces the bound `⟨1, …⟩`. So the target's content after this split
is exactly `H2` = "no convex polygon has Heesch number 2", the open crux of Heesch's problem: no
uniform bound for convex polygons is known, all known finite-Heesch convex polygons have Heesch
number 1 (Heesch 1968; Agaoka 2005, doi:10.15027/14186; Sugimoto arXiv:1802.00119), and
polygonization being available for free means the figure case of the convex uniform-bound problem
reduces to the polygon case.

* `H1` (**proved**, see `proofs/wpc-heesch-problem.R1.H2.R1.H1.lean`): every convex figure
  with a first corona is *polygonal*, i.e. its frontier is contained in the union of
  finitely many proper affine subspaces of the plane. The proof goes through the first
  corona: a tile with disjoint interior meeting the convex figure `S` meets it in a convex
  set with empty interior, hence in a point or a segment, and compactness of the finite
  first corona places every frontier point of `S` in such a tile.
* `H2` (the open crux, Heesch 1968 / Agaoka 2005 / Sugimoto 2018 territory): a convex
  polygonal figure that admits a second corona already tiles the plane. No convex polygon
  with Heesch number `≥ 2` is known; every known finite-Heesch convex polygon (Heesch's
  pentagon, Agaoka's heptagon with angles 60,100,100,160,160,160,160, Sugimoto's pentagon
  families) has Heesch number exactly `1`. See Y. Agaoka, "An example of convex heptagon
  with Heesch number one", Mem. Fac. Integr. Arts Sci. Hiroshima Univ. IV 31 (2005)
  117--123, doi:10.15027/14186, and T. Sugimoto, arXiv:1802.00119.

From the two steps, the bound of `H2` is `1`: a non-tiling convex figure that could be
surrounded twice would violate `H2` (it admits the first corona by monotonicity of
`CanSurround`), and `H1` supplies the polygonal frontier that `H2` needs.
-/
import OMAReductions.R_wpc_heesch_problem_R1
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Tactic

namespace OMA.R_wpc_heesch_problem_R1_H2_R1

open OMA.S_wpc_heesch_problem

/-- Every convex figure with a first corona is polygonal: its frontier is covered by
finitely many proper affine subspaces of the plane (finitely many flat sides).
Proved in the step file of this reduction. -/
def H1 : Prop :=
  ∀ S : Set Plane, IsFigure S → Convex ℝ S → CanSurround S 1 →
    ∃ L : Finset (AffineSubspace ℝ Plane),
      (∀ l ∈ L, l ≠ ⊤) ∧ frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)

/-- The open convex crux: a convex figure with polygonal frontier and two coronas tiles
the plane (no convex polygon with Heesch number `≥ 2` is known). -/
def H2 : Prop :=
  ∀ S : Set Plane,
    IsFigure S → Convex ℝ S →
    (∃ L : Finset (AffineSubspace ℝ Plane),
      (∀ l ∈ L, l ≠ ⊤) ∧ frontier S ⊆ ⋃ l ∈ L, (l : Set Plane)) →
    CanSurround S 2 → TilesPlane S

theorem main : H1 → H2 → OMA.R_wpc_heesch_problem_R1.H2 := by
  intro h1 h2
  refine ⟨1, ?_⟩
  intro S hfig hconv _ hnotile n hsurr
  by_contra hn
  have hn2 : 2 ≤ n := by omega
  have h2surr : CanSurround S 2 := OMA.R_wpc_heesch_problem_R1.canSurround_mono hn2 hsurr
  have h1surr : CanSurround S 1 := OMA.R_wpc_heesch_problem_R1.canSurround_mono (by omega) hsurr
  exact hnotile (h2 S hfig hconv (h1 S hfig hconv h1surr) h2surr)

end OMA.R_wpc_heesch_problem_R1_H2_R1
