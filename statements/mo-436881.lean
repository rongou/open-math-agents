import Mathlib

/-!
# Interior conormal observation for a parabolic equation

Source: https://mathoverflow.net/questions/436881

The post places the observation set inside the domain. On the square
(-2,2)² we ask for zero flux in every unit direction throughout (-1,1)².
This includes the unit normals to any observing hypersurface there.
It does not address a different observation on the exterior boundary.
The constant diffusivity is one, so the divergence of the flux is the
sum of the two pure second derivatives. The potential is continuous.
-/

namespace OMA.S_mo_436881

open Set

noncomputable def dx (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) := deriv (fun z => u z y t) x
noncomputable def dy (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) := deriv (fun z => u x z t) y

theorem main : ∃ (p : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ),
    Continuous p ∧ Continuous (fun z : ℝ × ℝ × ℝ => u z.1 z.2.1 z.2.2) ∧
    (∀ x y t : ℝ, x ∈ Ioo (-2) 2 → y ∈ Ioo (-2) 2 → t ∈ Ioo 0 1 →
      DifferentiableAt ℝ (u x y) t ∧
      DifferentiableAt ℝ (fun z => u z y t) x ∧
      DifferentiableAt ℝ (fun z => u x z t) y ∧
      DifferentiableAt ℝ (fun z => dx u z y t) x ∧
      DifferentiableAt ℝ (fun z => dy u x z t) y ∧
      deriv (u x y) t - (dx (dx u) x y t + dy (dy u) x y t) + p (x,y) * u x y t = 0) ∧
    (∀ x y, u x y 0 = u₀ x y) ∧
    (∀ x y t : ℝ, x ∈ Icc (-2) 2 → y ∈ Icc (-2) 2 → t ∈ Ioo 0 1 →
      x = -2 ∨ x = 2 ∨ y = -2 ∨ y = 2 → u x y t = 0) ∧
    (∀ x y t : ℝ, x ∈ Ioo (-1) 1 → y ∈ Ioo (-1) 1 → t ∈ Ioo 0 1 →
      ∀ a b : ℝ, a^2 + b^2 = 1 → dx u x y t * a + dy u x y t * b = 0) ∧
    (∀ x y : ℝ, x ∈ Ioo (-1) 1 → y ∈ Ioo (-1) 1 → u₀ x y = 1) := by sorry

end OMA.S_mo_436881
