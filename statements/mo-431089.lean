import Mathlib
/-! # Bounded operator on L² of the plane
https://mathoverflow.net/questions/431089

Parametric counterexample: U denotes Tricomi's function; the only special-function identity required is U(0,1,t)=1 away from the origin.
-/
namespace OMA.S_mo_431089
open MeasureTheory Complex
open scoped ComplexConjugate
open ComplexConjugate
noncomputable def T (U : ℂ → ℂ → ℂ → ℂ) (l μ : ℂ) (f : ℂ → ℂ) (z : ℂ) := ∫ w : ℂ, f (z-w) * U ((l-μ)/(2*l)) 1 (l/2*(‖w‖ : ℂ)^2) * exp (-l/4 * (‖w‖ : ℂ)^2 - I*l/2 * ((z * conj w).im : ℂ))
theorem main : ∀ U : ℂ → ℂ → ℂ → ℂ, (∀ t : ℂ, t ≠ 0 → U 0 1 t = 1) → ¬ (∀ l μ : ℂ, 0 < l.re → 0 < l.im → ∀ f : ℂ → ℂ, MemLp f 2 volume → MemLp (T U l μ f) 2 volume) := by sorry
end OMA.S_mo_431089
