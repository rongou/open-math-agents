import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Divergence of gradient steps with arbitrary separating halfspaces

Source: https://mathoverflow.net/questions/339557

The feasible set is the singleton origin in the Euclidean plane. The objective is
the negative first coordinate and hence globally Lipschitz and differentiable.
The increment identity gives its exact gradient. Each halfspace has boundary
through the origin, strictly excludes the gradient-step point, and the next
iterate is a nearest point in that halfspace in squared Euclidean distance.

Starting at the feasible origin, the first coordinate grows by at least half
each positive step size, irrespective of whether the schedule tends to zero.
Thus the method diverges for positive vanishing schedules whose sums diverge
when the separator may be chosen as below. This concerns arbitrary separating
oracles, without quantitative restrictions on their normals. The final
assertion gives divergence even for a fixed oracle depending only on the
queried point and positive step sizes tending to zero.
-/

namespace OMA.S_mo_339557

open Filter

abbrev Point := ℝ × ℝ

def dot (n x : Point) : ℝ := n.1 * x.1 + n.2 * x.2

def sqDistance (x y : Point) : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def objective (x : Point) : ℝ := -x.1

def advance (step : ℝ) (x : Point) : Point := (x.1 + step, x.2)

def SeparatingProjection (normal input output : Point) : Prop :=
  0 < dot normal input ∧ dot normal output = 0 ∧
    ∀ z : Point, dot normal z ≤ 0 → sqDistance output input ≤ sqDistance z input

theorem main :
    (∀ x y : Point, (objective x - objective y) ^ 2 ≤ sqDistance x y) ∧
    (∀ x h : Point, objective (x.1 + h.1, x.2 + h.2) - objective x = dot (-1, 0) h) ∧
    (∀ steps : ℕ → ℝ, (∀ t, 0 < steps t) →
      ∃ iterates normals : ℕ → Point,
        iterates 0 = (0, 0) ∧
        (∀ t, SeparatingProjection (normals t) (advance (steps t) (iterates t)) (iterates (t + 1))) ∧
        (∀ t, (iterates t).1 + steps t / 2 ≤ (iterates (t + 1)).1) ∧
        (Tendsto (fun t => ∑ j ∈ Finset.range t, steps j) atTop atTop →
          Tendsto (fun t => (iterates t).1) atTop atTop)) ∧
    (∃ oracle : Point → Point, ∃ (steps : ℕ → ℝ) (iterates : ℕ → Point),
      (∀ z : Point, z ≠ (0, 0) → 0 < dot (oracle z) z) ∧
      iterates 0 = (0, 0) ∧
      (∀ t, 0 < steps t) ∧ Tendsto steps atTop (nhds 0) ∧
      (∀ t, let z := advance (steps t) (iterates t)
        SeparatingProjection (oracle z) z (iterates (t + 1))) ∧
      Tendsto (fun t => (iterates t).1) atTop atTop) := by
  sorry

end OMA.S_mo_339557
