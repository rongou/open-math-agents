import Mathlib

/-!
# Seemingly elementary geometric problem in R^3 which requires the axiom of choice

Source: https://mathoverflow.net/questions/145657
Credit: @bry789123-star

The post looks for maps `F` from the unit sphere `S²` of `ℝ³` to itself such that
`F X` is orthogonal to `X`, with one of two extra properties, and states as a known
fact that no such map has the Strong property: whenever three vectors `X₁, X₂, X₃`
are (linearly) independent, `F X₁, F X₂, F X₃` are independent too.
This non-existence is what is stated here. The post's question (whether the axiom
of choice is needed for maps with the Weak property) is not what is stated.
-/

namespace OMA.S_mo_145657

/-- The unit sphere of `ℝ³`: the vectors `X` with `X · X = 1`. -/
abbrev S2 : Type := {X : Fin 3 → ℝ // X ⬝ᵥ X = 1}

theorem main : ¬ ∃ F : S2 → S2,
    (∀ X : S2, (F X).1 ⬝ᵥ X.1 = 0) ∧
    (∀ X₁ X₂ X₃ : S2, LinearIndependent ℝ ![X₁.1, X₂.1, X₃.1] →
      LinearIndependent ℝ ![(F X₁).1, (F X₂).1, (F X₃).1]) := by
  sorry

end OMA.S_mo_145657
