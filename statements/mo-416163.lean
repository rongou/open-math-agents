import Mathlib
/-!
# An invariant of 2 × 2 × 2 tensors
For the MathOverflow question on nontrivial SL invariants, we exhibit Cayley's
hyperdeterminant in the special case (n₁,n₂,n₃) = (2,2,2). It is invariant
under each SL₂ action and nonconstant.
Source: https://mathoverflow.net/questions/416163
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_416163
abbrev Tensor := Fin 2 → Fin 2 → Fin 2 → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def hyper (a : Tensor) : ℂ :=
  (a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 -
  4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0)
def act1 (g : Mat) (a : Tensor) : Tensor := fun i j k => ∑ l, g i l * a l j k
def act2 (g : Mat) (a : Tensor) : Tensor := fun i j k => ∑ l, g j l * a i l k
def act3 (g : Mat) (a : Tensor) : Tensor := fun i j k => ∑ l, g k l * a i j l
theorem main :
    (∀ (g : Mat) (a : Tensor), Matrix.det g = 1 →
      hyper (act1 g a) = hyper a ∧ hyper (act2 g a) = hyper a ∧ hyper (act3 g a) = hyper a) ∧
    (∃ a b : Tensor, hyper a ≠ hyper b) := by sorry
end OMA.S_mo_416163