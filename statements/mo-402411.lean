import Mathlib

/-!
# Greedy packing of three regular polygons in a triangle

Source: https://mathoverflow.net/questions/402411

The affirmative answer to the main polygon-packing question is stated here.
Tangency is allowed, and the greedy rule permits any area-maximizing choice
at each step. The universal statement includes even numbers of sides.
-/

namespace OMA.S_mo_402411

open MeasureTheory
open scoped BigOperators

noncomputable def regularPolygon (m : ℕ) (center : ℂ) (radius angle : ℝ) : Set ℂ :=
  convexHull ℝ (Set.range fun j : Fin m =>
    center + (radius : ℂ) *
      Complex.exp (((angle + 2 * Real.pi * (j.val : ℝ) / m : ℝ) : ℂ) * Complex.I))

def IsRegularPolygon (m : ℕ) (P : Set ℂ) : Prop :=
  ∃ (center : ℂ) (radius angle : ℝ), 0 < radius ∧
    P = regularPolygon m center radius angle

def Fits (T : Set ℂ) (P : Fin 3 → Set ℂ) (i : Fin 3) (Q : Set ℂ) : Prop :=
  Q ⊆ T ∧ ∀ j < i, Disjoint (interior (P j)) (interior Q)

def IsPacking (m : ℕ) (T : Set ℂ) (P : Fin 3 → Set ℂ) : Prop :=
  ∀ i, IsRegularPolygon m (P i) ∧ Fits T P i (P i)

def IsGreedy (m : ℕ) (T : Set ℂ) (P : Fin 3 → Set ℂ) : Prop :=
  IsPacking m T P ∧
    ∀ i Q, IsRegularPolygon m Q → Fits T P i Q → volume Q ≤ volume (P i)

theorem main :
    ∀ m : ℕ, 3 ≤ m → ∀ a b c : ℂ,
      let T := convexHull ℝ ({a, b, c} : Set ℂ)
      (interior T).Nonempty →
      ∀ P : Fin 3 → Set ℂ, IsGreedy m T P →
        ∀ Q : Fin 3 → Set ℂ, IsPacking m T Q →
          (∑ i, volume (Q i)) ≤ ∑ i, volume (P i) := by
  sorry

end OMA.S_mo_402411
