import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.Basic

/-!
# Alexandrov's Polyhedral Approximation of Nonnegatively Curved Surfaces

This file formalizes the core metric-geometric ingredients of A. D. Alexandrov's
polyhedral approximation theorem for closed surfaces of nonnegative curvature
(MathOverflow 485417):

1. Existence and well-definedness of Euclidean comparison triangles and comparison
   angles in arbitrary metric spaces.
2. Monotonicity of the Euclidean comparison angle with respect to the opposite side
   length (the core mechanism behind Alexandrov's Lemma 3 when non-convex polyhedral
   triangles are replaced along shorter geodesics) and preservation of nonnegative
   angle defect (discrete Gaussian curvature >= 0) at polyhedral vertices.
3. Gromov-Hausdorff distortion control from an epsilon-net with an eta-approximating
   polyhedral metric: existence of a surjective correspondence with distortion <= 2*eps + eta.
4. Exact spherical-to-chordal comparison on the unit sphere S^2 in R^3:
   the Euclidean chord length equals 2 * sin(d_S2 / 2) and satisfies the cubic
   approximation bound 0 <= d_S2(u, v) - ||u - v|| <= d_S2(u, v)^3 / 24.
-/

namespace OMA.S_mo_485417

/-- Law-of-cosines comparison cosine for side lengths `a`, `b`, `c`. -/
noncomputable def compCos (a b c : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)

/-- Euclidean comparison angle opposite side `c` in a model triangle with sides `a`, `b`, `c`. -/
noncomputable def compAngle (a b c : ℝ) : ℝ :=
  Real.arccos (compCos a b c)

/-- Standard Euclidean distance on `ℝ × ℝ`. -/
noncomputable def euclidDist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- A relation `R ⊆ X × Y` is a correspondence of Gromov-Hausdorff distortion at most `δ`. -/
def HasGHDistortion {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (R : Set (X × Y)) (δ : ℝ) : Prop :=
  (∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧
  (∀ y : Y, ∃ x : X, (x, y) ∈ R) ∧
  (∀ x x' : X, ∀ y y' : Y, (x, y) ∈ R → (x', y') ∈ R → |dist x x' - dist y y'| ≤ δ)

/-- Standard Euclidean dot product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard Euclidean norm on `ℝ³`. -/
noncomputable def euclidNorm3 (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (dot3 u u)

/-- Geodesic distance on the unit sphere `S² ⊂ ℝ³`. -/
noncomputable def sphereDist (u v : Fin 3 → ℝ) : ℝ :=
  Real.arccos (dot3 u v)

/-- Core metric-geometric theorem for Alexandrov's polyhedral approximation:
(1) Euclidean model comparison triangles exist in any metric space;
(2) comparison angles are monotone in the opposite side length and preserve
    nonnegative vertex angle defect under CBB(0) comparison;
(3) an `ε`-net carrying an `η`-approximating metric admits a Gromov-Hausdorff
    correspondence of distortion at most `2 * ε + η`;
(4) on the unit sphere `S²`, Euclidean chord lengths satisfy `‖u - v‖ = 2 sin(d_S² / 2)`
    and `0 ≤ d_S²(u, v) - ‖u - v‖ ≤ d_S²(u, v)³ / 24`. -/
theorem main :
    (∀ (X : Type) [MetricSpace X] (x y z : X),
      x ≠ y → x ≠ z →
        -1 ≤ compCos (dist x y) (dist x z) (dist y z) ∧
        compCos (dist x y) (dist x z) (dist y z) ≤ 1 ∧
        0 ≤ compAngle (dist x y) (dist x z) (dist y z) ∧
        compAngle (dist x y) (dist x z) (dist y z) ≤ Real.pi ∧
        ∃ P Q : ℝ × ℝ,
          euclidDist2 (0, 0) P = dist x y ∧
          euclidDist2 (0, 0) Q = dist x z ∧
          euclidDist2 P Q = dist y z) ∧
    ((∀ a b c' c : ℝ, 0 < a → 0 < b → 0 ≤ c' → c' ≤ c →
        compAngle a b c' ≤ compAngle a b c) ∧
     (∀ (X : Type) [MetricSpace X] (k : ℕ) (hk : 0 < k) (o : X)
        (p : Fin k → X) (α : Fin k → ℝ),
        (∀ i : Fin k,
          let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
          compAngle (dist o (p i)) (dist o (p j)) (dist (p i) (p j)) ≤ α i) →
        (∑ i : Fin k, α i) ≤ 2 * Real.pi →
        0 ≤ 2 * Real.pi - ∑ i : Fin k,
          let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
          compAngle (dist o (p i)) (dist o (p j)) (dist (p i) (p j)))) ∧
    (∀ (X V : Type) [MetricSpace X] [MetricSpace V]
      (ι : V → X) (ε η : ℝ),
      0 ≤ ε → 0 ≤ η →
      (∀ x : X, ∃ v : V, dist x (ι v) ≤ ε) →
      (∀ u v : V, |dist u v - dist (ι u) (ι v)| ≤ η) →
      ∃ R : Set (X × V), HasGHDistortion R (2 * ε + η)) ∧
    (∀ u v : Fin 3 → ℝ,
      euclidNorm3 u = 1 → euclidNorm3 v = 1 →
        -1 ≤ dot3 u v ∧ dot3 u v ≤ 1 ∧
        euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (sphereDist u v / 2) ∧
        0 ≤ sphereDist u v - euclidNorm3 (fun i => u i - v i) ∧
        sphereDist u v - euclidNorm3 (fun i => u i - v i) ≤ sphereDist u v ^ 3 / 24) := by
  sorry

end OMA.S_mo_485417
