import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace OMA.S_mo_407624

/--
In MathOverflow question 407624 ("Bounds on error term in prime number theorem directly from
exponential sum estimates"), the answer wraps the classical route from a zero-free region
(Lemma A, Titchmarsh §3.10), the truncated explicit formula for Chebyshev's $\psi(x)$
(Lemma B, Montgomery–Vaughan §12.1), and the reciprocal zero-sum bound from Riemann–von
Mangoldt (Lemma C, Titchmarsh §9.4) into an explicit PNT remainder theorem.

We formalize this deduction: for $1 \le T \le x$, positive nonincreasing $\theta$, positive
nondecreasing $\phi$, constant $c_0 > 0$, and any finite set $Z \subset \mathbb{C}$ of
nontrivial zeros with $|\operatorname{Im}\rho| \le T$ and
$\operatorname{Re}\rho \le 1 - c_0\,\theta(2|\operatorname{Im}\rho| + 1)/\phi(2|\operatorname{Im}\rho| + 1)$,
the explicit formula error
$\left\|\psi_x - x + \sum_{\rho \in Z} x^\rho / \rho\right\| \le C_1 x \log x / T$
and reciprocal sum bound $\sum_{\rho \in Z} \|\rho\|^{-1} \le C_2 (\log T)^2$ imply
$$|\psi_x - x| \le C_2 x (\log x)^2 \exp\!\left(-\frac{c_0\,\theta(2T+1)\log x}{\phi(2T+1)}\right)
  + \frac{C_1 x \log x}{T}.$$

Credit: @yhay81
-/
theorem main :
    ∀ (x T ψ_x c₀ C₁ C₂ : ℝ) (θ φ : ℝ → ℝ) (Z : Finset ℂ),
      1 ≤ T → T ≤ x → 0 < c₀ → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ u, 0 ≤ u → 0 < θ u) →
      (∀ u v, 0 ≤ u → u ≤ v → θ v ≤ θ u) →
      (∀ u, 0 ≤ u → 0 < φ u) →
      (∀ u v, 0 ≤ u → u ≤ v → φ u ≤ φ v) →
      (∀ ρ ∈ Z, |ρ.im| ≤ T ∧ ρ.re ≤ 1 - c₀ * θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1)) →
      ‖(ψ_x : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ ≤ C₁ * x * Real.log x / T →
      (∑ ρ ∈ Z, ‖ρ‖⁻¹) ≤ C₂ * (Real.log T) ^ 2 →
      |ψ_x - x| ≤
        C₂ * x * (Real.log x) ^ 2 * Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) +
        C₁ * x * Real.log x / T := by
  sorry

end OMA.S_mo_407624
