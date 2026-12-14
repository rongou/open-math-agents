import Mathlib

/-! # Converse to Howe–Zhu's criterion for absolute simplicity of abelian varieties over finite fields
https://mathoverflow.net/questions/513334

Test necessity already on elliptic curves, which are absolutely simple by dimension.
We use the point-count formula for the Frobenius polynomial of an elliptic curve.
-/
namespace OMA.S_mo_513334

noncomputable def frobTrace {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) : ℤ :=
  (p : ℤ) + 1 - (1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun (x,y) =>
    y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)).card : ℕ)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p)), E.IsElliptic →
    ∀ π : ℂ, π^2 - (frobTrace E : ℂ)*π + p = 0 → ∀ d : ℕ, 0 < d →
    IntermediateField.adjoin ℚ ({π^d} : Set ℂ) = IntermediateField.adjoin ℚ {π} := by sorry
end OMA.S_mo_513334
