import Mathlib

namespace OMA.S_mo_253676

/-- The $L^4$ integral of a finite Fourier series over $[0, 2\pi]$ equals $2\pi$ times
the sum of $c_a \overline{c_b} c_d \overline{c_e}$ over all 4-tuples $(a, b, d, e)$
satisfying $a + d = b + e$. -/
theorem main :
    ∀ (S : Finset ℤ) (c : ℤ → ℂ),
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        ((‖∑ a ∈ S, c a * Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))‖ ^ 4 : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ) *
        ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S,
          if a + d = b + e then c a * starRingEnd ℂ (c b) * c d * starRingEnd ℂ (c e) else 0 := by
  sorry

end OMA.S_mo_253676
