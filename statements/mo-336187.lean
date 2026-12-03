import Mathlib

/-!
Source: https://mathoverflow.net/questions/336187
Formalization: AI-generated with Codex, submitted by @Genbox.

For the two-dimensional complex Lie algebra with [x,y] = y, the invariant symmetric bilinear forms are exactly the scalar multiples of the form taking value one on (x,x) and zero on the other basis pairs. They are therefore all degenerate.
-/
namespace OMA.S_mo_336187

theorem main : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
    let B := fun (u v : Fin 2 → ℂ) =>
      u 0 * M 0 0 * v 0 + u 0 * M 0 1 * v 1 +
      u 1 * M 1 0 * v 0 + u 1 * M 1 1 * v 1
    let bracket := fun (u v : Fin 2 → ℂ) => ![0, u 0 * v 1 - u 1 * v 0]
    ((∀ u v, B u v = B v u) ∧ (∀ u v w, B (bracket u v) w = B u (bracket v w))) ↔
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := by sorry

end OMA.S_mo_336187