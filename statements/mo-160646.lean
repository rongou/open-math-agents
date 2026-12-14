import Mathlib
/-! # Inverse of Polylogarithm
Source: https://mathoverflow.net/questions/160646
The order -3 polylogarithm has the rational expression
Li_{-3}(z) = z(1+4z+z²)/(1-z)⁴. We disprove existence of an inverse
on the open unit disk already for this order (which is a complex order).
-/
namespace OMA.S_mo_160646
noncomputable def liNegThree (z : ℂ) : ℂ := z * (1 + 4*z + z^2) / (1-z)^4
 theorem main : ∃ g : ℂ → ℂ, ∀ z : ℂ, ‖z‖ < 1 → g (liNegThree z) = z := by sorry
end OMA.S_mo_160646
