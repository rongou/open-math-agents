import Mathlib

/-!
# A367147: A bounded-distance bijection between two rotated triangular grids

Source: https://oeis.org/A367147
Credit: @bufoproover

The tile-based bijection has a maximum distance of about 0.9659, and
Hopcroft–Karp matchings on finite sections give smaller distances. The
conjecture is that there is a bijection between the two entire infinite
triangular grids for which every matched pair is at Euclidean distance at
most √2 / 2.

Both grids have unit spacing and share the origin. Index the first grid by
all integer pairs `(i, j)` using the basis `(1, 0)` and `(1/2, √3/2)`.
Index the second grid by the same pairs using the basis obtained by rotating
the first basis counterclockwise by π/6 about the origin. In these
coordinates, the embeddings are `(i + j/2, √3 j/2)` and
`(√3 i/2, i/2 + j)`, respectively.

A solution is any bijection of the two grids satisfying the inclusive bound
at every point. The enumeration of the tile-based bijection does not
constrain this bijection. The source also notes that no method using only
local rearrangements is known; such a method is not required by the bound.
-/

namespace OMA.S_oeis_a367147

noncomputable def triangularPoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ) + (p.2 : ℝ) / 2, Real.sqrt 3 * (p.2 : ℝ) / 2]

noncomputable def rotatedTriangularPoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt 3 * (p.1 : ℝ) / 2, (p.1 : ℝ) / 2 + (p.2 : ℝ)]

theorem main :
    ∃ f : (ℤ × ℤ) ≃ (ℤ × ℤ), ∀ p : ℤ × ℤ,
      dist (triangularPoint p) (rotatedTriangularPoint (f p)) ≤ Real.sqrt 2 / 2 := by
  sorry

end OMA.S_oeis_a367147
