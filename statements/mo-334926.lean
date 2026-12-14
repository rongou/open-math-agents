import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card

/-!
# MathOverflow 334926: Combinatorial Face Complexes vs. Regular CW Complexes

We formalize the combinatorial cell complex axioms of MathOverflow 334926 (including the
edit requiring the 1-skeleton to be the Hasse diagram of a lattice with every face an
interval of that lattice) and answer whether these axioms suffice to yield a regular CW
complex:

1. **General consequences**: Distinct faces of equal dimension have nonempty intersection of
   strictly smaller dimension, and every face of positive dimension contains at least two
   0-cells.
2. **Counterexample satisfying the lattice-interval hypothesis**: On the 3-dimensional
   Boolean lattice `Bool × Bool × Bool`, taking the 8 vertices, 12 Hasse edges, and the
   full interval `[⊥, ⊤]` as a single 2-face satisfies all combinatorial axioms and the
   lattice-interval condition, yet the 2-face boundary has every vertex of degree `3` and
   Euler characteristic `8 - 12 = -4 ≠ 0 = χ(S¹)`, so it cannot bound a 2-cell in any
   regular CW complex.
3. **Counterexample with a valid closed 2-manifold skeleton**: On `Fin 7`, taking the
   7-vertex minimal triangulation of the 2-torus (7 vertices, 21 edges, 14 triangles) as
   the boundary of a single 3-face satisfies all combinatorial axioms, has every 1-face and
   2-face satisfying the spherical Euler-Poincare relation, has every 2-face boundary
   2-regular, and has every edge incident to exactly 2 triangles, yet the 3-face boundary
   has Euler characteristic `7 - 21 + 14 = 0 ≠ 2 = χ(S²)`, so it cannot bound a 3-cell.
4. **Positive 2-dimensional criterion**: In any 2-dimensional combinatorial face complex,
   requiring every 2-face boundary to be 2-regular (so its 1-skeleton is a disjoint union
   of cycles) forces the Euler-Poincare boundary condition `χ(∂f) = 1 - (-1)^(dim f)` on
   every face of positive dimension.
-/

namespace OMA.S_mo_334926

/-- A finite combinatorial face complex on vertex set `V` satisfying the axioms of
MathOverflow 334926: 0-faces are singletons, 1-faces are 2-element edges, face inclusion is
strictly dimension-increasing and graded by codimension-1 faces, and nonempty intersections
of faces are faces satisfying the exact dimension-minimum characterization of inclusion. -/
structure CombinatorialFaceComplex (V : Type) [DecidableEq V] where
  faces : Finset (Finset V)
  dim : Finset V → ℕ
  nonempty_of_mem : ∀ f ∈ faces, f.Nonempty
  dim_zero_iff : ∀ f ∈ faces, dim f = 0 ↔ f.card = 1
  dim_one_iff : ∀ f ∈ faces, dim f = 1 ↔ f.card = 2
  vertex_mem : ∀ f ∈ faces, ∀ v ∈ f, ({v} : Finset V) ∈ faces
  strict_mono : ∀ f₁ ∈ faces, ∀ f₂ ∈ faces, f₁ ⊂ f₂ → dim f₁ < dim f₂
  graded_cover : ∀ f ∈ faces, ∀ d : ℕ, dim f = d + 1 →
    (∃ g ∈ faces, g ⊆ f ∧ dim g = d) ∧
    ∀ v ∈ f, ∃ g ∈ faces, g ⊆ f ∧ dim g = d ∧ v ∈ g
  inter_closed : ∀ f₁ ∈ faces, ∀ f₂ ∈ faces, (f₁ ∩ f₂).Nonempty →
    f₁ ∩ f₂ ∈ faces ∧
    dim (f₁ ∩ f₂) ≤ min (dim f₁) (dim f₂) ∧
    (dim (f₁ ∩ f₂) = dim f₁ ↔ f₁ ⊆ f₂) ∧
    (dim (f₁ ∩ f₂) = dim f₂ ↔ f₂ ⊆ f₁)

/-- The proper faces contained in `f`, representing the combinatorial boundary `∂f`. -/
def boundaryFaces {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) (f : Finset V) : Finset (Finset V) :=
  K.faces.filter (fun g => g ⊂ f)

/-- The Euler characteristic `χ(∂f) = ∑_{g ⊂ f} (-1)^(dim g)` of the boundary of `f`. -/
def boundaryEuler {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) (f : Finset V) : ℤ :=
  ∑ g ∈ boundaryFaces K f, (-1 : ℤ) ^ K.dim g

/-- The Euler characteristic `χ(S^(d - 1)) = 1 - (-1)^d` of the `(d - 1)`-sphere. -/
def sphereEuler (d : ℕ) : ℤ :=
  1 - (-1 : ℤ) ^ d

/-- The Euler-Poincare necessary condition for a regular CW complex face poset:
every face of dimension `d ≥ 1` has boundary Euler characteristic `χ(S^(d - 1))`. -/
def IsEulerianComplex {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) : Prop :=
  ∀ f ∈ K.faces, 1 ≤ K.dim f → boundaryEuler K f = sphereEuler (K.dim f)

/-- The degree of vertex `v` in the 1-skeleton of the boundary of `f`. -/
def boundaryVertexDeg {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) (f : Finset V) (v : V) : ℕ :=
  ((boundaryFaces K f).filter (fun e => K.dim e = 1 ∧ v ∈ e)).card

/-- A 2-face has a 2-regular boundary 1-skeleton (a necessary condition for `∂f ≅ S¹`). -/
def HasCycleBoundary {V : Type} [DecidableEq V]
    (K : CombinatorialFaceComplex V) (f : Finset V) : Prop :=
  ∀ v ∈ f, boundaryVertexDeg K f v = 2

/-- The additional lattice-interval hypothesis from the edit of MathOverflow 334926:
the 1-skeleton is the Hasse covering graph of a lattice on `V`, and every face is a
closed interval `[a, b]` of that lattice. -/
def IsLatticeIntervalComplex {V : Type} [DecidableEq V] [Lattice V]
    (K : CombinatorialFaceComplex V) : Prop :=
  (∀ u v : V,
    (({u, v} : Finset V) ∈ K.faces ∧ K.dim {u, v} = 1) ↔
    (u < v ∧ ∀ w : V, ¬ (u < w ∧ w < v)) ∨ (v < u ∧ ∀ w : V, ¬ (v < w ∧ w < u))) ∧
  (∀ f ∈ K.faces, ∃ a b : V, a ≤ b ∧ ∀ x : V, x ∈ f ↔ a ≤ x ∧ x ≤ b)

theorem main :
    (∀ (V : Type) [DecidableEq V] (K : CombinatorialFaceComplex V),
      (∀ f₁ ∈ K.faces, ∀ f₂ ∈ K.faces,
        f₁ ≠ f₂ → K.dim f₁ = K.dim f₂ → (f₁ ∩ f₂).Nonempty →
        K.dim (f₁ ∩ f₂) < K.dim f₁) ∧
      (∀ f ∈ K.faces, 1 ≤ K.dim f → 2 ≤ f.card)) ∧
    (∃ K : CombinatorialFaceComplex (Bool × Bool × Bool),
      IsLatticeIntervalComplex K ∧
      ¬ IsEulerianComplex K ∧
      ∃ f ∈ K.faces, K.dim f = 2 ∧
        boundaryEuler K f = -4 ∧
        (∀ v ∈ f, boundaryVertexDeg K f v = 3) ∧
        ¬ HasCycleBoundary K f) ∧
    (∃ K : CombinatorialFaceComplex (Fin 7),
      (∀ f ∈ K.faces, 1 ≤ K.dim f → K.dim f ≤ 2 →
        boundaryEuler K f = sphereEuler (K.dim f)) ∧
      (∀ f ∈ K.faces, K.dim f = 2 → HasCycleBoundary K f) ∧
      (∀ e ∈ K.faces, K.dim e = 1 →
        (K.faces.filter (fun t => K.dim t = 2 ∧ e ⊆ t)).card = 2) ∧
      ¬ IsEulerianComplex K ∧
      ∃ f ∈ K.faces, K.dim f = 3 ∧ boundaryEuler K f = 0) ∧
    (∀ (V : Type) [DecidableEq V] (K : CombinatorialFaceComplex V),
      (∀ f ∈ K.faces, K.dim f ≤ 2) →
      (∀ f ∈ K.faces, K.dim f = 2 → HasCycleBoundary K f) →
      IsEulerianComplex K) := by
  sorry

end OMA.S_mo_334926
