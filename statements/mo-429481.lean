import Mathlib

/-! Source: https://mathoverflow.net/questions/429481 -/

namespace OMA.S_mo_429481

open Matrix

/-- The two blocks of three coordinates are the two copies of the tangent
plane. Project the first two coordinate vectors to the plane, then use
cross product with the normal to obtain the other two columns. -/
noncomputable def frame (x : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 4) ℝ :=
  let a := x 0
  let b := x 1
  let c := x 2
  !![1-a*a, a*b, 0, -c;
    -a*b, b*b-1, c, 0;
    -a*c, b*c, -b, a;
    -a*b, 1-a*a, c, 0;
    1-b*b, -a*b, 0, c;
    -b*c, -a*c, -a, -b]

/-- The usual model of (T_xS^2 oplus T_xS^2) as two planes in
(mathbb R^3oplusmathbb R^3). -/
def tangentPair (x : Fin 3 → ℝ) (w : Fin 6 → ℝ) : Prop :=
  x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0 ∧
    x 0 * w 3 + x 1 * w 4 + x 2 * w 5 = 0

/-- These polynomial sections are a frame of the direct sum of two
copies of the tangent bundle of the unit two-sphere. -/
theorem main :
    (∀ i j, ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => frame x i j)) ∧
    ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      (∀ v, tangentPair x (frame x *ᵥ v)) ∧
      (∀ w, tangentPair x w → ∃! v, frame x *ᵥ v = w) := by sorry

end OMA.S_mo_429481
