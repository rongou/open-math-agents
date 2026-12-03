import Mathlib

/-!
# An upper bound for log(y^2 |eta(tau)|^6) on the upper half-plane

Source: https://arxiv.org/abs/1903.08779, Corollary 6.6 (Changwei Zhou, Effective upper bound
of analytic torsion under Arakelov metric)

For tau = x + i y in the upper half-plane (y > 0), the Dedekind eta function satisfies
log(y^2 |eta(tau)|^6) <= 2 log y - pi y / 2 + 6 / (pi y).

Modelling notes: eta is Mathlib's `ModularForm.eta`, defined as q^(1/24) times the infinite
product of (1 - q^n) over n >= 1, where q = exp(2 pi i tau) and q^(1/24) = exp(2 pi i tau / 24).
This is the eta function of the paper, whose expansion of |eta(tau)|^6 in the corollary is
exp(-pi y / 2) times the product of |1 - q^n|^6. The constant 6 / (pi y) is the one printed in
the corollary (its proof yields the sharper 3 / (pi y)).
-/

namespace OMA.S_arxiv_1903_08779

open Real

theorem main : ∀ τ : ℂ, 0 < τ.im →
    Real.log (τ.im ^ 2 * ‖ModularForm.eta τ‖ ^ 6) ≤
      2 * Real.log τ.im - π * τ.im / 2 + 6 / (π * τ.im) := by
  sorry

end OMA.S_arxiv_1903_08779
