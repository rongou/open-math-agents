import Mathlib

/-! # Riemann Existence Theorem for Real Curve
https://mathoverflow.net/questions/48164

A counterexample on the complex plane. The global power chart at zero gives index two;
the punctured restriction is a covering and the total surface is simply connected.
-/
namespace OMA.S_mo_48164
open Complex
noncomputable def sigma (z : ℂ) : ℂ := 1 - star z
def proj (z : ℂ) : ℂ := z ^ 2

theorem main : Function.Involutive sigma ∧ Differentiable ℂ (fun z : ℂ => sigma (star z)) ∧
    SimplyConnectedSpace ℂ ∧ Differentiable ℂ proj ∧ Function.Surjective proj ∧
    (∀ z, proj z = z ^ 2) ∧ (∀ z, deriv proj z = 0 ↔ z = 0) ∧
    IsCoveringMap (fun z : {w : ℂ // w ≠ 0} => (⟨proj z, pow_ne_zero 2 z.property⟩ : {w : ℂ // w ≠ 0})) ∧
    ¬ ∃ t : ℂ → ℂ, Function.Involutive t ∧ Differentiable ℂ (fun z : ℂ => t (star z)) ∧
      ∀ z, proj (t z) = sigma (proj z) := by sorry
end OMA.S_mo_48164
