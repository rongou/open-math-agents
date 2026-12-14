import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quasicompactness of transfer operators associated to IID matrix products

Source: https://mathoverflow.net/questions/132221 (question body).
Credit: @yhay81

In the setup of the question, the author studies transfer operators of the form
`(L f)(x) := ∫ f(A • x) dP(A)`
associated to a probability measure `P` acting on a space `X` (specifically `GL(2, ℝ)` acting
on `P^1(ℝ)`). We state the basic Markov-operator properties of `L`: for any probability space
`(G, P)` and any action `act : G → X → X`, the transfer operator `L f x = ∫ g, f (act g x) ∂P`
preserves constants, preserves nonnegativity, is a sup-norm contraction (`|f y| ≤ C` implies
`|L f x| ≤ C`), and is linear on functions with integrable orbit slices.

Not stated here: quasicompactness of `L` on Hölder spaces `C^ε(P^1)` under irreducibility
and non-compactness hypotheses (Bougerol–Lacroix Theorem V.2.5) and the open question on
extensions to general spaces.
-/

namespace OMA.S_mo_132221

open MeasureTheory

/-- The transfer operator `(L f)(x) = ∫ g, f (act g x) ∂P` for a probability measure `P`
and an action `act : G → X → X`. -/
noncomputable def transferOp {G X : Type} [MeasurableSpace G] (P : Measure G)
    (act : G → X → X) (f : X → ℝ) (x : X) : ℝ :=
  ∫ g, f (act g x) ∂P

/-- For any probability measure `P` on `G` and action `act : G → X → X`, the transfer operator
preserves constants, preserves nonnegativity, is a sup-norm contraction, and is linear on
integrable slices. -/
theorem main :
    ∀ (G X : Type) [MeasurableSpace G] (P : Measure G) [IsProbabilityMeasure P]
      (act : G → X → X),
      (∀ (c : ℝ) (x : X), transferOp P act (fun _ => c) x = c) ∧
      (∀ (f : X → ℝ), (∀ y, 0 ≤ f y) → ∀ x, 0 ≤ transferOp P act f x) ∧
      (∀ (f : X → ℝ) (C : ℝ), 0 ≤ C → (∀ y, |f y| ≤ C) →
        ∀ x, |transferOp P act f x| ≤ C) ∧
      (∀ (f₁ f₂ : X → ℝ) (a b : ℝ) (x : X),
        Integrable (fun g => f₁ (act g x)) P →
        Integrable (fun g => f₂ (act g x)) P →
        transferOp P act (fun y => a * f₁ y + b * f₂ y) x =
          a * transferOp P act f₁ x + b * transferOp P act f₂ x) := by
  sorry

end OMA.S_mo_132221
