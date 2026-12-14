import Mathlib

/-!
# Topological description of a blow up of a manifold along a submanifold

Source: https://mathoverflow.net/questions/287127
Credit: @marcusbuffett

Take the complex line and the submanifold consisting of its origin. The
normal bundle is the complex line, with projectivized completion the Riemann
sphere (the one-point compactification of the affine chart). Take the open
unit disk as the tubular neighborhood in both copies of the line. The
proposed gluing is non-Hausdorff, so it cannot be diffeomorphic to the blow-up.
-/

namespace OMA.S_mo_287127

inductive DiskIdentification : (ℂ ⊕ OnePoint ℂ) → (ℂ ⊕ OnePoint ℂ) → Prop
  | identify (z : ℂ) (hz : ‖z‖ < 1) : DiskIdentification (.inl z) (.inr (z : OnePoint ℂ))

abbrev GluedLine := Quot DiskIdentification

theorem main :
    ¬ T2Space GluedLine := by
  sorry

end OMA.S_mo_287127
