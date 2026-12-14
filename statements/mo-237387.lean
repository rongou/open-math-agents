import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Constructing Extreme Points in Reflexive Banach Spaces (`mo-237387`)

In `mo-237387`, the author asks whether, given an uncountable collection of extreme points
in the dual unit ball `Ba(X*)` of a reflexive Banach space `X`, there is a direct
constructive way to exhibit an uncountable collection of extreme points in the primal unit
ball `Ba(X)` (without invoking the Lindenstrauss–Phelps Baire-category proof).

We formalize the exact geometric mechanism and its sharpness using Mathlib's
`NormedAddCommGroup`, `NormedSpace ℝ`, `InnerProductSpace ℝ`, `Metric.closedBall`, and
`Set.extremePoints`:
1. **Strict convexity ⇒ extreme unit sphere & unique norm attainment**: In any strictly
   convex real normed space `X`, every unit vector lies in `Set.extremePoints ℝ (closedBall 0 1)`,
   and every norm-attaining unit functional `f : X →L[ℝ] ℝ` attains `1` at a unique point of
   `closedBall 0 1`.
2. **Constructive duality lifting under strict convexity + smoothness**: If `X` is both
   strictly convex and smooth, then any family `F ⊆ Set.extremePoints ℝ (closedBall (0 : X →L[ℝ] ℝ) 1)`
   of norm-attaining dual extreme points maps injectively (via the norm-attaining duality map)
   into `Set.extremePoints ℝ (closedBall (0 : X) 1)`. In particular, uncountability of `F`
   directly yields uncountability of `Set.extremePoints ℝ (closedBall (0 : X) 1)`.
3. **Inner product spaces**: Every real inner product space `H` is strictly convex, so every
   unit vector is an extreme point of `closedBall (0 : H) 1`, and each unit vector `y` is the
   unique point in `closedBall (0 : H) 1` where `⟪y, ·⟫_ℝ` attains `1`.
4. **Sharpness without strict convexity**: In the 2-dimensional reflexive space `ℝ × ℝ`
   equipped with the `ℓ^∞` product norm, the norm-1 functional `fst : ℝ × ℝ →L[ℝ] ℝ` attains
   `1` at `(1, 0) ∈ closedBall 0 1`, yet `(1, 0)` is NOT an extreme point of `closedBall 0 1`.
-/

namespace OMA.S_mo_237387

/-- Midpoint strict convexity of the unit ball of a real normed space. -/
def IsStrictlyConvexBall (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ‖x + y‖ < 2

/-- Smoothness of the unit sphere: every unit vector has a unique supporting unit functional. -/
def IsSmoothUnitSphere (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∀ f g : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 → f x = 1 → g x = 1 → f = g

theorem main :
    -- (1) Strict convexity implies every unit vector is an extreme point of the closed unit ball,
    --     and every unit functional attains 1 at most once on the closed unit ball.
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      IsStrictlyConvexBall X →
      (∀ z : X, ‖z‖ = 1 → z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1)) ∧
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∀ x y : X,
        x ∈ Metric.closedBall (0 : X) 1 → y ∈ Metric.closedBall (0 : X) 1 →
        f x = 1 → f y = 1 → x = y)) ∧
    -- (2) Under strict convexity + smoothness, any family F of norm-attaining dual extreme points
    --     lifts injectively into primal extreme points, preserving uncountability.
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      IsStrictlyConvexBall X → IsSmoothUnitSphere X →
      ∀ F : Set (X →L[ℝ] ℝ),
        F ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : X →L[ℝ] ℝ) 1) →
        (∀ f ∈ F, ∃ x ∈ Metric.closedBall (0 : X) 1, f x = 1) →
        (∃ φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1), Function.Injective φ) ∧
        (¬ Countable F → ¬ Countable (Set.extremePoints ℝ (Metric.closedBall (0 : X) 1)))) ∧
    -- (3) Real inner product spaces are strictly convex and realize unique Riesz norm attainment.
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      IsStrictlyConvexBall H ∧
      (∀ y : H, ‖y‖ = 1 →
        y ∈ Set.extremePoints ℝ (Metric.closedBall (0 : H) 1) ∧
        ∀ x ∈ Metric.closedBall (0 : H) 1, inner ℝ y x = 1 ↔ x = y)) ∧
    -- (4) Sharpness counterexample in (ℝ × ℝ, ‖·‖_∞): a norm-1 functional attaining 1 at a
    --     non-extreme point of the closed unit ball.
    (‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧
      ContinuousLinearMap.fst ℝ ℝ ℝ ((1 : ℝ), (0 : ℝ)) = 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∉ Set.extremePoints ℝ (Metric.closedBall (0 : ℝ × ℝ) 1)) := by
  sorry

end OMA.S_mo_237387
