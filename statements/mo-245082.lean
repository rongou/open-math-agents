import Mathlib

/-!
# A single coefficient for a difference of Fourier-algebra coefficients

Source: https://mathoverflow.net/questions/245082

For a discrete group, first choose the left vector from the sum of the
two positive coefficient functionals of the given left vectors. This
choice works for every pair of given right vectors. The resulting
right vector can be chosen with the Hilbert direct-sum norm bound.
-/

namespace OMA.S_mo_245082

open scoped lp

noncomputable def coefficient {G : Type*} [Group G] (x y : ℓ²(G, ℂ)) (s : G) : ℂ :=
  ∑' t : G, star (y t) * x (s⁻¹ * t)

theorem main :
    ∀ (G : Type) [Group G] (x w : ℓ²(G, ℂ)),
      ∃ u : ℓ²(G, ℂ),
        (∀ s : G, coefficient u u s = coefficient x x s + coefficient w w s) ∧
        ∀ y z : ℓ²(G, ℂ), ∃ v : ℓ²(G, ℂ),
          ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 ∧
          ∀ s : G, coefficient u v s = coefficient x y s - coefficient w z s := by
  sorry

end OMA.S_mo_245082
