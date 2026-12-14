import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Closed-Form Riemannian Hessian of the Karcher Mean on Positive Definite Matrices

For positive definite matrices $A_1, \dots, A_n \in \mathbb{S}_{++}^d$, the Karcher mean
minimizes the sum of squared affine-invariant geodesic distances
$$f(X) = \frac{1}{n} \sum_{i=1}^n \|\ln(X^{-1/2} A_i X^{-1/2})\|_F^2$$
with Riemannian gradient
$\mathrm{grad}\,f(X) = \frac{1}{n} \sum_{i=1}^n X^{1/2} \ln(X^{1/2} A_i^{-1} X^{1/2}) X^{1/2}$.

In the eigenbasis of each $H_i = \ln(X^{-1/2} A_i X^{-1/2})$ with eigenvalues
$\lambda_{i,1}, \dots, \lambda_{i,d}$, the Riemannian Hessian $\mathrm{Hess}\,f(X)[V]$ is
given in closed form by the Jacobi-field / Loewner operator with kernel
$$\psi(u) = \begin{cases} 1 & u = 0, \\ u \coth(u) & u \ne 0, \end{cases}
  \qquad
  \langle \mathrm{Hess}\,f(X)[V], V \rangle_X
  = \frac{2}{n} \sum_{i=1}^n \sum_{j,k=1}^d
      \psi\!\left(\frac{\lambda_{i,j} - \lambda_{i,k}}{2}\right) (\tilde{V}^{(i)}_{jk})^2.$$

We formalize:
1. **Hyperbolic Jacobi-Field ODE Derivation**: For every mode frequency $\omega \in \mathbb{R}$
   and terminal amplitude $v \in \mathbb{R}$, the explicit Jacobi mode $J_{\omega,v}(t)$ solves
   $J''(t) = \omega^2 J(t)$ with $J(0) = 0$, $J(1) = v$, and $J'(1) = \psi(\omega)\,v$.
2. **Exact Spectral Bounds on $\psi(u)$**: $\psi$ is even, satisfies $1 \le \psi(u) \le 1 + |u|$
   for all $u \in \mathbb{R}$, and $\psi(u) = 1 \iff u = 0$.
3. **Closed-Form Karcher Hessian Bounds**: For any $n \ge 1$ and spectral spread bound
   $|\lambda_{i,j} - \lambda_{i,k}| / 2 \le D_{\max}$, the closed-form Karcher Hessian satisfies
   $2 \|V\|_X^2 \le \langle \mathrm{Hess}\,f(X)[V], V \rangle_X \le 2(1 + D_{\max}) \|V\|_X^2$,
   with exact equality $2 \|V\|_X^2$ on commuting/scalar configurations.
4. **Explicit 1D ($d = 1$) Geodesic Verification**: Along the affine-invariant geodesic
   $\gamma(t) = x \exp(t v / x)$, the first and second geodesic derivatives of
   $f(\gamma(t)) = \frac{1}{n} \sum_{i=1}^n (\ln(A_i / \gamma(t)))^2$ are computed explicitly,
   confirming $\langle \mathrm{Hess}\,f(x)[v], v \rangle_x = 2 (v / x)^2$ and characterizing the
   unique stationary point as the geometric mean $x^* = \exp(\frac{1}{n} \sum_i \ln A_i)$.
-/

namespace OMA.S_mo_457970

open scoped BigOperators

/-- The hyperbolic Jacobi-field / Loewner Hessian kernel $\psi(u) = u \coth(u)$
(continuously extended by $\psi(0) = 1$). -/
noncomputable def hessKernel (u : ℝ) : ℝ :=
  if u = 0 then 1 else u * Real.cosh u / Real.sinh u

/-- Explicit solution $J_{\omega, v}(t)$ of the Jacobi equation $J''(t) = \omega^2 J(t)$
with boundary values $J(0) = 0$ and $J(1) = v$. -/
noncomputable def jacobiMode (ω v t : ℝ) : ℝ :=
  if ω = 0 then t * v else Real.sinh (ω * t) / Real.sinh ω * v

/-- First derivative $J'_{\omega, v}(t)$ of the Jacobi mode. -/
noncomputable def jacobiModeDeriv (ω v t : ℝ) : ℝ :=
  if ω = 0 then v else ω * Real.cosh (ω * t) / Real.sinh ω * v

/-- Closed-form Riemannian Hessian quadratic form $\langle \mathrm{Hess}\,f(X)[V], V \rangle_X$
of the Karcher mean objective $f(X) = \frac{1}{n} \sum_{i=1}^n \|\ln(X^{-1/2} A_i X^{-1/2})\|_F^2$
expressed in the eigenbases of $H_i = \ln(X^{-1/2} A_i X^{-1/2})$. -/
noncomputable def karcherHessQuad {n d : Nat}
    (lam : Fin n → Fin d → ℝ) (V : Fin n → Fin d → Fin d → ℝ) : ℝ :=
  (2 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d,
    hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2

/-- Scalar ($d = 1$) Karcher mean objective $f(x) = \frac{1}{n} \sum_{i=1}^n (\ln(A_i / x))^2$. -/
noncomputable def karcher1D {n : Nat} (A : Fin n → ℝ) (x : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (A i / x)) ^ 2

/-- Complete closed-form characterization and spectral analysis of the Riemannian Hessian of
the Karcher mean objective on $\mathbb{S}_{++}^d$. -/
theorem main :
    -- (1) Exact Jacobi-field ODE derivation of the Hessian kernel ψ(ω) = ω coth(ω).
    (∀ ω v : ℝ,
      jacobiMode ω v 0 = 0 ∧
      jacobiMode ω v 1 = v ∧
      (∀ t : ℝ,
        HasDerivAt (jacobiMode ω v) (jacobiModeDeriv ω v t) t ∧
        HasDerivAt (jacobiModeDeriv ω v) (ω ^ 2 * jacobiMode ω v t) t) ∧
      jacobiModeDeriv ω v 1 = hessKernel ω * v) ∧
    -- (2) Exact evenness, strict lower bound (strong convexity), and linear upper bound on ψ.
    (∀ u : ℝ,
      hessKernel (-u) = hessKernel u ∧
      1 ≤ hessKernel u ∧
      (hessKernel u = 1 ↔ u = 0) ∧
      hessKernel u ≤ 1 + |u|) ∧
    -- (3) Two-sided Riemannian Hessian bounds for the Karcher objective and flat commuting case.
    (∀ (n d : Nat), 0 < n →
      ∀ (lam : Fin n → Fin d → ℝ) (V : Fin n → Fin d → Fin d → ℝ) (normSq Dmax : ℝ),
        (∀ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (V i j k) ^ 2 = normSq) →
        (∀ i j k, |lam i j - lam i k| / 2 ≤ Dmax) →
        0 ≤ Dmax →
        2 * normSq ≤ karcherHessQuad lam V ∧
        karcherHessQuad lam V ≤ 2 * (1 + Dmax) * normSq ∧
        ((∀ i j k, lam i j = lam i k) → karcherHessQuad lam V = 2 * normSq)) ∧
    -- (4) Exact 1D (d = 1) geodesic first/second derivatives and unique geometric-mean minimizer.
    (∀ (n : Nat), 0 < n →
      ∀ (A : Fin n → ℝ), (∀ i, 0 < A i) →
        ∀ (x v : ℝ), 0 < x →
          HasDerivAt (fun t : ℝ => karcher1D A (x * Real.exp (t * (v / x))))
            ((2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * (v / x)) 0 ∧
          HasDerivAt (fun t : ℝ =>
              (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x * Real.exp (t * (v / x)) / A i)) * (v / x))
            (2 * (v / x) ^ 2) 0 ∧
          ((∑ i : Fin n, Real.log (x / A i) = 0) ↔
            x = Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (A i)))) := by
  sorry

end OMA.S_mo_457970
