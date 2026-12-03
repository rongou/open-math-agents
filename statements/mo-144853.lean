import Mathlib

/-!
# Hamiltonian circuit

Source: https://mathoverflow.net/questions/144853
Credit: @pankajarm

What is stated:
We refute Question 1 of the post: there exists a triangulation T of a closed disk with one
labelled vertex on the boundary (forming the single boundary loop) and n labelled vertices in
the interior, with no self-loops except the boundary edge and no multiple edges between two
interior vertices (curved arcs allowed), such that T admits no Hamiltonian circuit.

Reading choices:
- A triangulation of a closed 2-disk with 1 boundary vertex (0 : Fin (n + 1)) and n interior
  vertices (1, ..., n : Fin (n + 1)), curved arcs allowed, is modeled combinatorially as a
  finite orientable triangulated 2-manifold with a single 1-edge boundary component:
  * finite sets of edges (Fin numEdges, with distinguished boundary edge eb) and oriented
    triangles (Fin numFaces), where each triangle t has 3 vertices vert t i in cyclic order
    and 3 directed sides edge t i from vert t i to vert t (i + 1);
  * eb appears on exactly one dart bdry_dart and is a self-loop at vertex 0;
  * no other dart is a self-loop, and no two distinct edges connect the same pair of interior
    vertices;
  * every interior edge appears on exactly two darts with opposite orientations via a
    fixed-point-free involution opp (fixing only bdry_dart);
  * every vertex has a single-component link (each interior vertex link is a single cycle and
    the boundary vertex link is a single path from the head to the tail of eb, equivalently
    all corners at each vertex form a single orbit under nextCorner d = ((opp d).1, (opp d).2 + 1));
  * the 1-skeleton is connected and the Euler characteristic satisfies (n + 1) - E + F = 1,
    which by the classification of compact connected orientable surfaces with one boundary
    component uniquely characterizes the closed 2-disk.
- A Hamiltonian circuit on T is a bijection f : Fin (n + 1) ≃ Fin (n + 1) such that f i and
  f (i + 1) are adjacent along an edge of T for all i : Fin (n + 1).

Asks left out:
Question 2, which asks for the maximum number of edge flips needed to transform one such
triangulation into another as a function of n.

How it is settled:
Disproved by an explicit non-degenerate counterexample with n = 10 interior vertices (11
vertices, 29 edges, 19 triangles), obtained from the Kleetope of the triangular bipyramid on
the sphere by slitting one edge incident to vertex 0 and inserting a single boundary triangle
bounded by the boundary loop eb. The 6 face-center vertices form an independent set of size 6
in an 11-vertex graph, ruling out any Hamiltonian circuit.
-/

namespace OMA.S_mo_144853

/-- A combinatorial triangulation of a closed 2-disk with one boundary vertex (vertex 0) and
n interior vertices (vertices 1, ..., n), no self-loops except the boundary edge eb, and no
multiple edges between two interior vertices. -/
structure DiskTriangulation (n : ℕ) where
  numEdges : ℕ
  numFaces : ℕ
  eb : Fin numEdges
  vert : Fin numFaces → Fin 3 → Fin (n + 1)
  edge : Fin numFaces → Fin 3 → Fin numEdges
  bdry_dart : Fin numFaces × Fin 3
  opp : Fin numFaces × Fin 3 → Fin numFaces × Fin 3
  bdry_unique : ∀ d : Fin numFaces × Fin 3, edge d.1 d.2 = eb ↔ d = bdry_dart
  bdry_loop : vert bdry_dart.1 bdry_dart.2 = 0 ∧ vert bdry_dart.1 (bdry_dart.2 + 1) = 0
  no_interior_loops : ∀ t i, edge t i ≠ eb → vert t i ≠ vert t (i + 1)
  opp_bdry : opp bdry_dart = bdry_dart
  opp_ne_self : ∀ d : Fin numFaces × Fin 3, d ≠ bdry_dart → opp d ≠ d
  opp_invol : ∀ d : Fin numFaces × Fin 3, opp (opp d) = d
  opp_edge : ∀ d : Fin numFaces × Fin 3, edge (opp d).1 (opp d).2 = edge d.1 d.2
  opp_orient : ∀ d : Fin numFaces × Fin 3, d ≠ bdry_dart →
    vert (opp d).1 (opp d).2 = vert d.1 (d.2 + 1) ∧
    vert (opp d).1 ((opp d).2 + 1) = vert d.1 d.2
  edge_unique : ∀ d₁ d₂ : Fin numFaces × Fin 3,
    edge d₁.1 d₁.2 = edge d₂.1 d₂.2 → d₂ = d₁ ∨ d₂ = opp d₁
  edge_surj : ∀ e : Fin numEdges, ∃ t i, edge t i = e
  no_interior_multiedge : ∀ d₁ d₂ : Fin numFaces × Fin 3,
    vert d₁.1 d₁.2 ≠ 0 → vert d₁.1 (d₁.2 + 1) ≠ 0 →
    ((vert d₁.1 d₁.2 = vert d₂.1 d₂.2 ∧ vert d₁.1 (d₁.2 + 1) = vert d₂.1 (d₂.2 + 1)) ∨
     (vert d₁.1 d₁.2 = vert d₂.1 (d₂.2 + 1) ∧ vert d₁.1 (d₁.2 + 1) = vert d₂.1 d₂.2)) →
    edge d₁.1 d₁.2 = edge d₂.1 d₂.2
  vertex_link_single : ∀ x : Fin (n + 1),
    (∃ d : Fin numFaces × Fin 3, vert d.1 d.2 = x) ∧
    ∀ d₁ d₂ : Fin numFaces × Fin 3, vert d₁.1 d₁.2 = x → vert d₂.1 d₂.2 = x →
      ∃ k : ℕ, (fun d : Fin numFaces × Fin 3 => ((opp d).1, (opp d).2 + 1))^[k] d₁ = d₂
  connected : ∀ u v : Fin (n + 1),
    Relation.ReflTransGen (fun a b => ∃ t i, vert t i = a ∧ vert t (i + 1) = b) u v
  euler_disk : (n + 1 : ℤ) - (numEdges : ℤ) + (numFaces : ℤ) = 1

/-- Two vertices of a disk triangulation are adjacent if they are the endpoints of some dart. -/
def DiskTriangulation.Adj {n : ℕ} (T : DiskTriangulation n) (u v : Fin (n + 1)) : Prop :=
  ∃ t i, T.vert t i = u ∧ T.vert t (i + 1) = v

/-- A disk triangulation admits a Hamiltonian circuit if its vertices can be arranged in a
single cycle along edges of the triangulation. -/
def HasHamiltonianCircuit {n : ℕ} (T : DiskTriangulation n) : Prop :=
  ∃ f : Fin (n + 1) ≃ Fin (n + 1), ∀ i : Fin (n + 1), T.Adj (f i) (f (i + 1))

theorem main :
    ¬ ∀ (n : ℕ) (T : DiskTriangulation n), HasHamiltonianCircuit T := by
  sorry

end OMA.S_mo_144853
