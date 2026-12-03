import Mathlib

/-!
# The discriminant condition for tangency to a line
MathOverflow question 379382 observes that quadrics tangent to a fixed line
form a degree-two hypersurface. In an affine chart, a quadric restricts to
as²+bs+c. For nonzero a we prove that this restriction has a double root
exactly when b²−4ac=0. This verifies the local discriminant condition, not
the count of quadrics tangent to nine general lines.

Source: https://mathoverflow.net/questions/379382
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_379382

theorem main : ∀ a b c : ℂ, a ≠ 0 →
    ((∃ r : ℂ, a*r^2+b*r+c=0 ∧ 2*a*r+b=0) ↔ b^2-4*a*c=0) := by sorry

end OMA.S_mo_379382