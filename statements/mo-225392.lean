import Mathlib
/-!
# Opposite parabolics with a common split torus
In SL₂, the upper and lower triangular standard parabolics have the same
split diagonal torus, but are different. We exhibit the rational matrix
counterexample: rational points embed in the corresponding adelic groups.
The sets below are the actual determinant-one triangular and diagonal
matrices; the theorem also identifies their intersection.
Source: https://mathoverflow.net/questions/225392
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_225392
abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

def upper : Set Mat := {m | m.det = 1 ∧ m 1 0 = 0}
def lower : Set Mat := {m | m.det = 1 ∧ m 0 1 = 0}
def torus : Set Mat := {m | m.det = 1 ∧ m 1 0 = 0 ∧ m 0 1 = 0}

theorem main : upper ∩ lower = torus ∧ upper ≠ lower ∧
  (∀ t : ℚ, t ≠ 0 → (!![t, 0; 0, t⁻¹] : Mat) ∈ upper ∩ lower) := by sorry
end OMA.S_mo_225392