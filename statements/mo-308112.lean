import Mathlib

/-!
# MathOverflow 308112: Non-existence of an affine $\rho$-invariant rescaling for $\int_\rho^1 (W_t - W_{t-\rho})\,dW_t$

Source: https://mathoverflow.net/questions/308112

For $0 < \rho < 1$, the stochastic integral
$$X_\rho = \int_\rho^1 (W_t - W_{t-\rho})\,dW_t$$
is a mean-zero element of the second Wiener chaos with symmetric kernel
$f_\rho(x, y) = \tfrac{1}{2} \mathbf{1}_{\{\max(x,y) \ge \rho,\, |x-y| \le \rho\}}$ on $[0, 1]^2$.

Its second cumulant (variance) and third cumulant ($\mathbb{E}[X_\rho^3]$) are given by
$$\kappa_2(\rho) = 2 \iint_{[0,1]^2} f_\rho(x,y)^2\,dx\,dy, \qquad
  \kappa_3(\rho) = 8 \iiint_{[0,1]^3} f_\rho(x,y) f_\rho(y,z) f_\rho(z,x)\,dx\,dy\,dz.$$

For $\rho \in [1/2, 1]$, we evaluate these iterated integrals in closed form:
$\kappa_2(\rho) = \rho(1-\rho)$ and $\kappa_3(\rho) = (1-\rho)^2(4\rho - 1)$.
Consequently, the squared skewness $\kappa_3(\rho)^2 / \kappa_2(\rho)^3 = (1-\rho)(4\rho-1)^2 / \rho^3$
is not constant on $[1/2, 1)$, proving that no affine transformation $a(\rho) X_\rho + b(\rho)$
can make the distribution of $X_\rho$ independent of $\rho$.
-/

namespace OMA.S_mo_308112

/-- Second cumulant (variance) of $X_\rho = \int_\rho^1 (W_t - W_{t-\rho})\,dW_t$,
expressed as the iterated integral of $2 f_\rho(x, y)^2$ over $x < y$. -/
noncomputable def kappa2 (ρ : ℝ) : ℝ :=
  ∫ y in ρ..1, ∫ _x in (y - ρ)..y, (1 : ℝ)

/-- Third cumulant $\mathbb{E}[X_\rho^3]$ for $\rho \in [1/2, 1]$, expressed as
$6 \operatorname{Vol}\{(x,y,z) \in [0,1]^3 : x < y < z,\, y \ge \rho,\, z - x \le \rho\}$. -/
noncomputable def kappa3 (ρ : ℝ) : ℝ :=
  6 * ∫ z in ρ..1, ((∫ _x in (z - ρ)..ρ, (z - ρ)) + (∫ x in ρ..z, (z - x)))

theorem main :
    (∀ ρ : ℝ, (1 / 2 : ℝ) ≤ ρ → ρ ≤ 1 →
      kappa2 ρ = ρ * (1 - ρ) ∧ kappa3 ρ = (1 - ρ) ^ 2 * (4 * ρ - 1)) ∧
    (¬ ∃ c : ℝ, ∀ ρ : ℝ, (1 / 2 : ℝ) ≤ ρ → ρ < 1 →
      (kappa3 ρ) ^ 2 / (kappa2 ρ) ^ 3 = c) := by
  sorry

end OMA.S_mo_308112
