import Mathlib

/-! Source: https://mathoverflow.net/questions/459313 -/

namespace OMA.S_mo_459313

open MeasureTheory
open scoped ENNReal

/-- A phase in turns, so one turn is a full circle. -/
abbrev Phase := AddCircle (1 : ℝ)

noncomputable def direction (x : Phase) : ℂ := AddCircle.toCircle x

/-- Independent uniform phases for a walk with n steps indexed from one. -/
noncomputable def phases (n : ℕ) : Measure (Fin n → Phase) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

noncomputable def endpoint {n : ℕ} (σ : ℝ) (x : Fin n → Phase) : ℂ :=
  ∑ i, (((i.val + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) • direction (x i)

def nearBoth {n : ℕ} (σ ε : ℝ) : Set (Fin n → Phase) :=
  {x | ‖endpoint σ x‖ < ε ∧ ‖endpoint (1 - σ) x‖ < ε}

/-- A packing bound for the joint small-ball probability. With (n+1) steps
and (m) first-step rotations whose unit directions are pairwise at distance
at least (2arepsilon), the probability is at most (1/m).
In particular the joint probability is at most one half for radii at most one. -/
theorem main :
    (∀ (n : ℕ) (σ ε : ℝ) (S : Finset Phase),
      (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖) →
      (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1) ∧
    (∀ (n : ℕ) (σ ε : ℝ), ε ≤ 1 →
      phases (n + 1) (nearBoth σ ε) ≤ 1 / 2) := by sorry

end OMA.S_mo_459313
