import Mathlib

/-!
Source: https://mathoverflow.net/questions/496286

The edited question asks for a small straight-line approximation to the
complementary error function on the whole positive half-axis, with relative
error below one part in a thousand. The displayed Horner formula needs one
exponential, one division, and five polynomial multiply-add steps. All real
constants can be precomputed. The absolute-error inequality below certifies a
relative error of at most one part in five thousand, including at zero.
No answer was posted to the edited question on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_496286

open Real

noncomputable def tail (x : ℝ) := 1 - (2/√π) * ∫ t in (0:ℝ)..x, exp (-t^2)

noncomputable def horner (u : ℝ) :=
  500045 + u*(496760 + u*(490397 + u*(167155 + u*(609159 - 269502*u))))

noncomputable def fastTail (x : ℝ) :=
  let a : ℝ := 9/4
  let u := a/(a+x)
  (2/(√π*a*1000000)) * exp (-x^2) * u * horner u

theorem main : ∀ x : ℝ, 0 ≤ x → |fastTail x - tail x| ≤ tail x / 5000 := by
  sorry

end OMA.S_mo_496286
