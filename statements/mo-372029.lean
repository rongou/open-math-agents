import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definition of homogeneous Sobolev spaces

Source: https://mathoverflow.net/questions/372029 (question body).

The question discusses the homogeneous Sobolev norm
$\|f\|_{\dot{H}^s} = \left(\int_{\mathbb{R}^n} |\xi|^{2s} |\hat{f}(\xi)|^2\,d\xi\right)^{1/2}$
for $s > 0$ and asks why quotienting by polynomials (equivalently, excluding the zero
frequency $\xi = 0$) makes this quantity a genuine norm.

We formalize the finite-frequency discrete analogue: for nonzero frequency magnitudes
$w_k > 0$ ($k \in \operatorname{Fin} N$) and $s \in \mathbb{R}$, define
$$\|c\|_{\dot{H}^s} = \left(\sum_{k=0}^{N-1} w_k^{2s} c_k^2\right)^{1/2}.$$
We state that $\|\cdot\|_{\dot{H}^s}$ satisfies:
1. Definiteness: $\|c\|_{\dot{H}^s} = 0 \iff c = 0$.
2. Homogeneity: $\|a \cdot c\|_{\dot{H}^s} = |a| \|c\|_{\dot{H}^s}$.
3. Triangle inequality: $\|c + d\|_{\dot{H}^s} \le \|c\|_{\dot{H}^s} + \|d\|_{\dot{H}^s}$.
4. Midpoint log-convexity (interpolation):
   $\|c\|_{\dot{H}^{(s_1 + s_2)/2}}^2 \le \|c\|_{\dot{H}^{s_1}} \|c\|_{\dot{H}^{s_2}}$.

Conventions: frequencies are positive real weights `w : Fin N → ℝ` with `∀ k, 0 < w k`, and
`homSobolevNorm` uses `Real.sqrt` and `Real.rpow`.

Credit: @yhay81

Not stated here: the comparison between the tempered-distribution quotient definition
$\dot{H}^s_G(\mathbb{R}^n)$ and the completion definition $\dot{H}^s_N(\mathbb{R}^n)$ in
the continuous setting.
-/

namespace OMA.S_mo_372029

noncomputable def homSobolevNorm {N : ℕ} (w : Fin N → ℝ) (s : ℝ) (c : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin N, w k ^ (2 * s) * (c k) ^ 2)

theorem main :
    ∀ (N : ℕ) (w : Fin N → ℝ), (∀ k, 0 < w k) →
    ∀ (s : ℝ),
      (∀ c : Fin N → ℝ, homSobolevNorm w s c = 0 ↔ c = 0) ∧
      (∀ (a : ℝ) (c : Fin N → ℝ), homSobolevNorm w s (a • c) = |a| * homSobolevNorm w s c) ∧
      (∀ c d : Fin N → ℝ, homSobolevNorm w s (c + d) ≤ homSobolevNorm w s c + homSobolevNorm w s d) ∧
      (∀ (s₁ s₂ : ℝ) (c : Fin N → ℝ),
        homSobolevNorm w ((s₁ + s₂) / 2) c ^ 2 ≤ homSobolevNorm w s₁ c * homSobolevNorm w s₂ c) := by
  sorry

end OMA.S_mo_372029
