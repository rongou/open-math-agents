import Mathlib
/-!
# Linearization of the Jacobi map
The question states that the derivative of the Jacobi map at a Lie bracket
is the Chevalley–Eilenberg differential in degree two. Here is the explicit
six-term linearization, for arbitrary bilinear maps on a finite-dimensional
real vector space; the result specializes to Lie brackets and alternating
cochains. The Jacobi map uses the cyclic convention in the question.
Source: https://mathoverflow.net/questions/366570
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_366570
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Bil (n : ℕ) := V n →ₗ[ℝ] V n →ₗ[ℝ] V n

def deform {n : ℕ} (b c : Bil n) (t : ℝ) (x y : V n) : V n := b x y + t • c x y

def jac {n : ℕ} (b c : Bil n) (t : ℝ) (x y z : V n) : V n :=
  deform b c t x (deform b c t y z) + deform b c t y (deform b c t z x) +
  deform b c t z (deform b c t x y)

theorem main : ∀ (n : ℕ) (b c : Bil n) (x y z : V n),
  HasDerivAt (fun t => jac b c t x y z)
    (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
      b z (c x y) + c z (b x y)) 0 := by sorry
end OMA.S_mo_366570