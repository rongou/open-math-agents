import Mathlib

/-!
# A first-order operator a^i d_i for which the Bogovskii-type solvability fails
Source: https://mathoverflow.net/questions/302546
The asker wants a version of Bogovskii's theorem (solve A u = f, u in W^{1,q}_0, with
estimate) for a first-order operator A = a^i d_i with restrictions on the coefficients.
Here we show that a restriction is necessary: for the operator A u = d_1 u^1 (coefficients
a^1 = e_1, a^2 = 0, rank one) on the unit square, and f(x) = cos(2 pi x_2), which has
mean zero on the square, f is NOT in the L^q-closure of A(C_c^1) for any q in [1, infinity];
precisely, every compactly supported C^1 field u in the open square satisfies
dist_{L^q}(A u, f) >= 1/2.  Since W^{1,q}_0 is the W^{1,q}-closure of C_c^1 and A is
continuous W^{1,q} -> L^q, no u in W^{1,q}_0 solves A u = f (nor approximately).
-/

namespace OMA.S_mo_302546

open MeasureTheory

theorem main : ∀ (q : ENNReal), 1 ≤ q →
    ∀ u : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      tsupport u ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 →
      ENNReal.ofReal (1 / 2) ≤
        eLpNorm (fun x : ℝ × ℝ => (fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2)) q
          ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_302546
