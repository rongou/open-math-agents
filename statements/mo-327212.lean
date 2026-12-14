import Mathlib

/-!
# MathOverflow 327212: A priori estimate for the linear elliptic Neumann problem

For the linear elliptic Neumann problem
$$-\Delta u + k u = f \quad \text{in } \Omega, \qquad \partial_\nu u|_{\partial \Omega} = 0$$
with $k > 0$ and $f \in L^\infty(\Omega)$, we establish the explicit a priori $L^\infty$ and
gradient $L^\infty$ (and Lipschitz gradient) estimates in 1D on $\Omega = (0, L)$:
$$\|u\|_{L^\infty([0, L])} \le \frac{M}{k}, \qquad \|u'\|_{L^\infty([0, L])} \le 2 M L$$
whenever $|f(x)| \le M$ on $[0, L]$.
-/

namespace OMA.S_mo_327212

theorem main :
    ∀ (L k M : ℝ), 0 < L → 0 < k → 0 ≤ M →
      ∀ (u u' u'' f : ℝ → ℝ),
        (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x) →
        (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x) →
        u' 0 = 0 →
        u' L = 0 →
        (∀ x ∈ Set.Icc (0 : ℝ) L, -u'' x + k * u x = f x) →
        (∀ x ∈ Set.Icc (0 : ℝ) L, |f x| ≤ M) →
        (∀ x ∈ Set.Icc (0 : ℝ) L, |u x| ≤ M / k) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) L, |u' x| ≤ 2 * M * L) := by
  sorry

end OMA.S_mo_327212
