import Mathlib

namespace OMA.S_mo_498625

/-- The geometric realization in barycentric coordinates on the vertex set. -/
def realization {m : ℕ} (T : AbstractSimplicialComplex (Fin m)) :
    Set (Fin m → ℝ) :=
  { x | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ s ∈ T.faces, ∀ v ∉ s, x v = 0 }

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SphereTriangulation {m : ℕ} (n : ℕ) (T : AbstractSimplicialComplex (Fin m)) :=
  ↥(realization T) ≃ₜ ↥(Metric.sphere (0 : Ambient n) 1)

def IsPLSphere {m : ℕ} (n : ℕ) (T : AbstractSimplicialComplex (Fin m)) : Prop :=
  ∃ (G : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (p : Fin m ↪ (Fin (n + 1) → ℝ)),
    G.faces = (fun s : Finset (Fin m) => s.map p) '' T.faces ∧
    G.space = { x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ a, x a = 0 } ∧
    ∀ s ∈ G.faces, ∃ a : Fin (n + 1), ∀ x ∈ s, x a = 0

/-- The ball homeomorphism carries the embedded realization of T onto its entire boundary. -/
def TriangulatesBallWithBoundary {m l : ℕ} (n : ℕ)
    (T : AbstractSimplicialComplex (Fin m)) (U : AbstractSimplicialComplex (Fin l))
    (e : SphereTriangulation n T) (j : Fin m ↪ Fin l) : Prop :=
  (∀ s ∈ T.faces, s.map j ∈ U.faces) ∧
  ∃ h : ↥(realization U) ≃ₜ ↥(Metric.closedBall (0 : Ambient n) 1),
    ∀ y : realization U, (h y : Ambient n) ∈ Metric.sphere (0 : Ambient n) 1 ↔
      ∃ x : realization T,
        y.val = Function.extend j x.val 0 ∧ (h y : Ambient n) = (e x : Ambient n)

def IsSimplicialMap {V W : Type*} (T : AbstractSimplicialComplex V)
    (C : AbstractSimplicialComplex W) (f : V → W) : Prop := by
  classical
  exact ∀ s ∈ T.faces, s.image f ∈ C.faces

def ExtendsOverBall {m : ℕ} {V : Type*} (n : ℕ)
    (T : AbstractSimplicialComplex (Fin m)) (C : AbstractSimplicialComplex V)
    (e : SphereTriangulation n T) (f : Fin m → V) : Prop :=
  ∃ (l : ℕ) (U : AbstractSimplicialComplex (Fin l)) (j : Fin m ↪ Fin l) (g : Fin l → V),
    TriangulatesBallWithBoundary n T U e j ∧ IsSimplicialMap U C g ∧
    ∀ v : Fin m, g (j v) = f v

def IsConnectedBySphereTests {V : Type*} (C : AbstractSimplicialComplex V) (k : ℤ) :
    Prop :=
  ∀ i : ℤ, -1 ≤ i → i ≤ k →
    ∀ (m : ℕ) (T : AbstractSimplicialComplex (Fin m)) (e : SphereTriangulation (i + 1).toNat T)
      (f : Fin m → V),
      IsSimplicialMap T C f → ExtendsOverBall (i + 1).toNat T C e f

def IsConnectedByPLSphereTests {V : Type*} (C : AbstractSimplicialComplex V) (k : ℤ) :
    Prop :=
  ∀ i : ℤ, -1 ≤ i → i ≤ k →
    ∀ (m : ℕ) (T : AbstractSimplicialComplex (Fin m)) (e : SphereTriangulation (i + 1).toNat T)
      (f : Fin m → V),
      IsPLSphere (i + 1).toNat T → IsSimplicialMap T C f → ExtendsOverBall (i + 1).toNat T C e f

/--
Connor asks whether testing simplicial extensions over balls on all triangulated spheres
gives the same definition of k-connectedness as testing on PL spheres, for every finite
abstract simplicial complex.
https://mathoverflow.net/questions/498625

The first sentence gives the range from -1 through k and specifies S^i and B^(i+1).
They are modeled by the unit sphere and closed unit ball in real dimension i+1.
The standard locally finite triangulations of these compact spaces are finite, so their
vertex sets can be labeled by Fin. Realization uses barycentric coordinates.
The first sentence requires agreement on the boundary and on its vertices. The embedding
identifies T with the whole boundary subcomplex. Its realization is extension by zero,
and the ball homeomorphism restricts along it to the given sphere homeomorphism. The map g
agrees with f after the vertex identification. Both tests use topological ball triangulations.

The second sentence calls the restricted test object a PL i-sphere and describes a
subdivision of a simplex boundary. That boundary has dimension i for an (i+1)-simplex,
so the geometric model is the boundary of the standard (i+1)-simplex. The geometric
complex has the same faces as T after relabeling, covers that boundary, and each simplex
lies in a boundary facet.

Numerical controls used all 76 labeled target graphs on at most four vertices. At i = -1 the
empty boundary map fills a point exactly when the target has a vertex. At i = 0 both tests use
two boundary vertices. For all 1105 ordered endpoint maps, existence of an interval filling
by a path agreed with reachability in the target graph. The standard simplex boundary has
0, 2, and 3 vertices for i = -1, 0, and 1 respectively.
-/
theorem main :
    ∀ (V : Type*) [Finite V] (C : AbstractSimplicialComplex V) (k : ℤ),
      IsConnectedBySphereTests C k ↔ IsConnectedByPLSphereTests C k := by
  sorry

end OMA.S_mo_498625
