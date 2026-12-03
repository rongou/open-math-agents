import Mathlib

/-!
# Convexified threshold of a function

Source: https://mathoverflow.net/questions/101589
Credit: @TeranUpchurch

Question (MathOverflow 101589, Anton Sukhinov, 2012; CC BY-SA 3.0). Let `f` be an integrable
function on the plane with `0 ≤ f(x,y) ≤ 1` and `f(x,y) = 0` whenever `x² + y² ≥ R`. Among all
functions `c` that take only the values `0` and `1` and have convex support, find one that
minimizes `∬_{x² + y² < R} |f(x,y) - c(x,y)| dx dy`. Without the convexity constraint the
minimizer is the threshold `t = 1` on `{f ≥ 1/2}` and `t = 0` elsewhere.

The source also asks for the discrete analogue. Given points `p_1, …, p_N` in the plane with
values `0 ≤ v(p_i) ≤ 1`, find a convex polygon `P` that minimizes
`∑_{p_i ∈ P} (1 - v(p_i)) + ∑_{p_i ∉ P} v(p_i)`.

The question asks for a minimizer in each setting, and the source proposes no formula for one.
`main` states that both minimization problems are attained: a minimizer exists for every
admissible `f`, and for every finite weighted point set.

Translation choices:
* The plane is `ℝ × ℝ` with Lebesgue measure `volume`. The source's `R` is kept literally,
  with no sign condition, and the objective is the integral over `{x² + y² < R}` as written.
  The source allows any convenient norm; we keep the stated L¹ distance.
* A binary function with convex support is a function `c : ℝ × ℝ → ℝ` with
  `c (x, y) ∈ {0, 1}` everywhere whose support `{c ≠ 0}` is convex. Equivalently, `c` is the
  indicator function of a convex set. Such a set is null-measurable, so every integral below
  is a genuine Lebesgue integral of a bounded function on a set of finite measure.
* In the discrete version the points form a set: an injective family `p : Fin N → ℝ × ℝ`.
  A convex polygon is the convex hull of a finite set of points, and `p_i ∈ P` means
  membership in this closed set. Degenerate polygons (a segment, a point, the empty set) are
  allowed. A thin triangle realises the same points of the family inside, so this does not
  change the infimum.
-/

namespace OMA.S_mo_101589

open MeasureTheory

/-- `c` takes only the values `0` and `1`, and its support is convex. -/
def IsConvexBinary (c : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, c p = 0 ∨ c p = 1) ∧ Convex ℝ (Function.support c)

/-- The source's objective `∬_{x² + y² < R} |f(x,y) - c(x,y)| dx dy`. -/
noncomputable def objective (R : ℝ) (f c : ℝ × ℝ → ℝ) : ℝ :=
  ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R}, |f q - c q|

open scoped Classical in
/-- The discrete objective `∑_{p_i ∈ P} (1 - v(p_i)) + ∑_{p_i ∉ P} v(p_i)`. -/
noncomputable def discreteCost {N : ℕ} (p : Fin N → ℝ × ℝ) (v : Fin N → ℝ)
    (P : Set (ℝ × ℝ)) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => p i ∈ P), (1 - v i)) +
    ∑ i ∈ Finset.univ.filter (fun i => p i ∉ P), v i

/-- Both minimization problems of the question are attained: a convex-support binary function
minimizing the L¹ distance to `f` on the disc exists, and so does an optimal convex polygon. -/
theorem main :
    (∀ (R : ℝ) (f : ℝ × ℝ → ℝ), Integrable f → (∀ q, 0 ≤ f q ∧ f q ≤ 1) →
      (∀ q : ℝ × ℝ, R ≤ q.1 ^ 2 + q.2 ^ 2 → f q = 0) →
      ∃ c : ℝ × ℝ → ℝ, IsConvexBinary c ∧
        ∀ t : ℝ × ℝ → ℝ, IsConvexBinary t → objective R f c ≤ objective R f t) ∧
    (∀ (N : ℕ) (p : Fin N → ℝ × ℝ) (v : Fin N → ℝ), Function.Injective p →
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      ∃ S : Finset (ℝ × ℝ), ∀ T : Finset (ℝ × ℝ),
        discreteCost p v (convexHull ℝ (S : Set (ℝ × ℝ))) ≤
          discreteCost p v (convexHull ℝ (T : Set (ℝ × ℝ)))) := by
  sorry

end OMA.S_mo_101589
