import Mathlib

/-!
# Minima of the Minkowski-Hlawka functional on convex bodies

Source: https://mathoverflow.net/questions/130866

For a set `S ⊆ ℝⁿ`, a lattice `L ⊂ ℝⁿ` is `S`-admissible if `L ∩ S ⊆ {0}`, and the critical
determinant `Δ(S)` is the infimum of the determinants of the `S`-admissible lattices. For a
star-shaped body `S`, the Minkowski-Hlawka theorem gives `1 < vol(S) / Δ(S)` (Gruber, Convex and
Discrete Geometry). The functional `S ↦ vol(S) / Δ(S)` is invariant under linear maps.

**Question.** Does `S ↦ vol(S) / Δ(S)` attain its greatest lower bound (1) on the space of compact
star-shaped bodies, and (2) on the space of convex bodies that contain the origin as an interior
point? The source is mainly interested in the existence of minima, especially for convex bodies;
for `0`-symmetric convex bodies the existence is classical (and in the plane the value of the
minimum is the Reinhardt conjecture).

`main` states that the answer to (2) is yes in every dimension `n ≥ 2`: some convex body `K₀`
containing the origin in its interior satisfies `vol(K₀) / Δ(K₀) ≤ vol(K) / Δ(K)` for every such
convex body `K`. In dimension `1` the answer to (2) is no, since for `K = [-a, b]` with
`0 < a ≤ b` one has `vol(K) / Δ(K) = (a + b) / b`, whose infimum `1` is not attained.

Formalization. A lattice in `ℝⁿ` is given by a basis `b` of `EuclideanSpace ℝ (Fin n)`; it is the
`ℤ`-span of `b`, and its determinant is the square root of the Gram determinant of `b`. A convex
body containing the origin as an interior point is a compact convex set `K` with `0 ∈ interior K`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_130866

open MeasureTheory

abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

def lattice {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) : Submodule ℤ (E n) :=
  Submodule.span ℤ (Set.range b)

noncomputable def latticeDet {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n)) : ℝ :=
  Real.sqrt (Matrix.of fun i j => inner ℝ (b i) (b j)).det

def IsAdmissible {n : ℕ} (S : Set (E n)) (b : Module.Basis (Fin n) ℝ (E n)) : Prop :=
  ∀ v ∈ lattice b, v ∈ S → v = 0

noncomputable def criticalDet {n : ℕ} (S : Set (E n)) : ℝ :=
  sInf (latticeDet '' {b | IsAdmissible S b})

noncomputable def ratio {n : ℕ} (S : Set (E n)) : ℝ :=
  (volume S).toReal / criticalDet S

def IsConvexBodyAroundOrigin {n : ℕ} (K : Set (E n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (0 : E n) ∈ interior K

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ K₀ : Set (E n), IsConvexBodyAroundOrigin K₀ ∧
      ∀ K : Set (E n), IsConvexBodyAroundOrigin K → ratio K₀ ≤ ratio K := by
  sorry

end OMA.S_mo_130866
