import Mathlib
/-! # Representing an algebraic cycle by differential forms
https://mathoverflow.net/questions/261601

Period coordinates on `(ℂ/(ℤ+τℤ))²`, identifying the curves via their
isomorphism. The ordered real one-forms are dx₁,dy₁,dx₂,dy₂ (unit
periods); the six two-form coordinates use increasing lexicographic pairs.
Invariant forms in these coordinates compute torus de Rham cohomology.
-/
namespace OMA.S_mo_261601
abbrev One := Fin 4 → ℂ
abbrev Two := Fin 6 → ℂ
def wedge (a b : One) : Two := ![a 0*b 1-a 1*b 0, a 0*b 2-a 2*b 0, a 0*b 3-a 3*b 0, a 1*b 2-a 2*b 1, a 1*b 3-a 3*b 1, a 2*b 3-a 3*b 2]
def z₁ (t : ℂ) : One := ![1,t,0,0]
def z₂ (t : ℂ) : One := ![0,0,1,t]
/-- Integration of the wedge product over the product torus. -/
def pair (a b : Two) : ℂ := a 0*b 5-a 1*b 4+a 2*b 3+a 3*b 2-a 4*b 1+a 5*b 0
/-- Integration after pullback to (x,y,x,y). -/
def diagIntegral (b : Two) : ℂ := b 0+b 2-b 3+b 5
theorem main : ∀ τ : ℂ, 0 < τ.im →
  let a := z₁ τ; let b := z₂ τ; let A := z₁ (star τ); let B := z₂ (star τ)
  ∀ η : Two, pair ((star τ - τ)⁻¹ • (wedge a A + wedge b B - wedge a B - wedge b A)) η = diagIntegral η := by sorry
end OMA.S_mo_261601
