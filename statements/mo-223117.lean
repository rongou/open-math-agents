import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform Stirling asymptotics for the Mellin moment of a power of K
Source: https://mathoverflow.net/questions/223117
Credit: @davidNbreslauer

Use the positive real integral representation of the modified Bessel K.
For each fixed positive integer n, we give the leading term and the first
direction-dependent correction as x+y grows, uniformly for x,y nonnegative.
-/

namespace OMA.S_mo_223117
open MeasureTheory Set
noncomputable section

def K (v t : ℝ) : ℝ :=
  (∫ s : ℝ, Real.exp (v*s - t*Real.cosh s)) / 2

def moment (n : ℕ) (x y : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), t^((n:ℝ)*(x+y)) * (K (x-y) t)^n

def leading (n : ℕ) (x y : ℝ) : ℝ :=
  let m := (n:ℝ)*(x+y)+1
  2^((n:ℝ)*(x+y-1)) * Real.Gamma (n*x+1/2) * Real.Gamma (n*y+1/2) *
    (n:ℝ)^(-m) * (n:ℝ)^((n:ℝ)/2) * (2*Real.pi/m)^(((n:ℝ)-1)/2)

def correction (n : ℕ) (x y : ℝ) : ℝ :=
  let d := (n:ℝ)-1
  let m := (n:ℝ)*(x+y)+1
  d/4 + ((n:ℝ)*(x-y)/m)^2 * d*(d-1)/12

theorem main : ∀ n : ℕ, 0<n →
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ x y : ℝ, 0≤x → 0≤y → M≤x+y →
      |moment n x y / leading n x y - 1 -
        correction n x y / ((n:ℝ)*(x+y)+1)| ≤ C / ((n:ℝ)*(x+y)+1)^2 := by
  sorry

end
end OMA.S_mo_223117
