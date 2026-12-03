import Mathlib

namespace OMA.S_mo_360441

/-- For `Gr(2,4)`, imposing the two coordinate hyperplanes `p₁₂=p₁₃=0`
reduces the Plücker quadric to `p₁₄ p₂₃=0`, the union of two coordinate
planes. This explicit special section addresses the geometry behind
MathOverflow 360441; its Hilbert series and the Grassmannian identification
are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (p12 p13 p14 p23 p24 p34 : ℂ),
    (p12=0 ∧ p13=0 ∧ p12*p34-p13*p24+p14*p23=0) ↔
      ((p12=0 ∧ p13=0 ∧ p14=0) ∨ (p12=0 ∧ p13=0 ∧ p23=0)) := by
  sorry

end OMA.S_mo_360441
