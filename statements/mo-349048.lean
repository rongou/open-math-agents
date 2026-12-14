import Mathlib

namespace OMA.S_mo_349048

/-- Euclidean squared distance in `ℝ³`. -/
def distSq3 (p q : Fin 3 → ℝ) : ℝ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2

/-- Euclidean squared distance in `ℝ²`. -/
def distSq2 (u v : Fin 2 → ℝ) : ℝ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2

/-- Closed unit ball in `ℝ³` centered at `c`. -/
def unitBall (c : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {p | distSq3 p c ≤ 1}

/-- The three centers of the linear configuration of three tangent unit balls:
`(-2, 0, 0)`, `(0, 0, 0)`, `(2, 0, 0)`. -/
def linCenter : Fin 3 → (Fin 3 → ℝ)
  | ⟨0, _⟩ => ![-2, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 0]
  | ⟨2, _⟩ => ![2, 0, 0]

/-- The three centers of the triangular configuration of three mutually tangent
unit balls: `(-1, 0, 0)`, `(1, 0, 0)`, `(0, √3, 0)`. -/
noncomputable def triCenter : Fin 3 → (Fin 3 → ℝ)
  | ⟨0, _⟩ => ![-1, 0, 0]
  | ⟨1, _⟩ => ![1, 0, 0]
  | ⟨2, _⟩ => ![0, Real.sqrt 3, 0]

/-- Union of the three unit balls in the linear configuration. -/
def linBalls : Set (Fin 3 → ℝ) :=
  ⋃ i : Fin 3, unitBall (linCenter i)

/-- Union of the three unit balls in the triangular configuration. -/
def triBalls : Set (Fin 3 → ℝ) :=
  ⋃ i : Fin 3, unitBall (triCenter i)

/-- A non-expanding (1-Lipschitz) wrapping of a set `K ⊆ ℝ³` by a square
`[0, s]²` of side length `s ≥ 0`. -/
def WrapsBySquare (s : ℝ) (K : Set (Fin 3 → ℝ)) : Prop :=
  0 ≤ s ∧ ∃ f : (Fin 2 → ℝ) → (Fin 3 → ℝ),
    (∀ u v, (∀ k, 0 ≤ u k ∧ u k ≤ s) → (∀ k, 0 ≤ v k ∧ v k ≤ s) →
      distSq3 (f u) (f v) ≤ distSq2 u v) ∧
    (∀ p ∈ K, ∃ u, (∀ k, 0 ≤ u k ∧ u k ≤ s) ∧ f u = p)

/-- Geometric comparison and wrapping lower bound for MO 349048
("Wrapping juggling balls"):

1. The triangular centers are pairwise at distance `2` (three mutually tangent
   unit balls), and every pair of points in the triangular union of three unit
   balls has Euclidean distance at most `4` (`distSq3 p q ≤ 16`).
2. Any non-expanding (1-Lipschitz) wrapping of the linear configuration of
   three tangent unit balls by a square `[0, s]²` requires `s ≥ 3 √2`
   (equivalently `s² ≥ 18`), because the endpoints `(-3, 0, 0)` and `(3, 0, 0)`
   are at distance `6`.
3. The surface area `10 π + 2 √3` of the convex hull of the triangular
   configuration is strictly smaller than the surface area `12 π` of the convex
   hull of the linear configuration. -/
theorem main :
    (∀ i j : Fin 3, i ≠ j → distSq3 (triCenter i) (triCenter j) = 4) ∧
    (∀ p ∈ triBalls, ∀ q ∈ triBalls, distSq3 p q ≤ 16) ∧
    (∀ s : ℝ, WrapsBySquare s linBalls → 18 ≤ s ^ 2) ∧
    (10 * Real.pi + 2 * Real.sqrt 3 < 12 * Real.pi) := by
  sorry

end OMA.S_mo_349048
