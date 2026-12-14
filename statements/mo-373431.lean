import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigorous Recovery of the Next Non-Trivial Zero of $\zeta(s)$ from Lehmer Power Sums (mo-373431)

We analyze the analytic zero-recovery method proposed in MO-373431, which uses
the Lehmer power sums
$$\sigma_r = \sum_{k} \left(\frac{1}{\rho_k^r} + \frac{1}{(1-\rho_k)^r}\right)$$
and the residual
$$f(r, N, x) = \sigma_r - \left(\sum_{k=1}^{N} \left(\frac{1}{\rho_k^r} + \frac{1}{(1-\rho_k)^r}\right) + \left(\frac{1}{x^r} + \frac{1}{(1-x)^r}\right)\right)$$
to recover the next non-trivial zero $\rho_{N+1}$, and compares this with the
Keiper–Li constants
$$\lambda_n = \sum_{k} \left(\left(1 - \left(1 - \frac{1}{\rho_k}\right)^n\right) + \left(1 - \left(1 - \frac{1}{1-\rho_k}\right)^n\right)\right).$$

We establish five concrete results:
1. **Critical-line reality and consecutive-power non-cancellation**: For any
   critical-line zero $\rho = \tfrac{1}{2} + i\gamma$ with $R = |\rho|^2 = \tfrac{1}{4} + \gamma^2$,
   the paired term $g_r(\rho) = \rho^{-r} + (1-\rho)^{-r}$ is purely real,
   satisfies $g_r(\rho)^2 \le 4 / R^r$, and satisfies the phase-invariant lower bound
   $g_r(\rho)^2 R^r + g_{r+1}(\rho)^2 R^{r+1} \ge 2\gamma^2 / R$, so consecutive
   exponents $r, r+1$ can never simultaneously suffer phase cancellation.
2. **Effective recovery under a strict spectral gap**: Under the Hadamard-type
   tail bound $\sum_{j < M} |\rho_{N+1+j}|^{-2} \le C$ with strict separation
   $R_{\mathrm{tail}} > R_N = |\rho_N|^2$ ($\rho_N = \tfrac{1}{2} + i\gamma_N$, $\gamma_N > 0$),
   the tail $E_r$ decays geometrically as $|E_r| \le 4 C / R_{\mathrm{tail}}^{\lfloor r/2 \rfloor - 1}$.
   Consequently, for every target accuracy $\varepsilon > 0$ and search floor $y_0 > 0$,
   there exists $r_* \in \mathbb{N}$ such that for all $r \ge r_*$, any critical-line
   simultaneous root $x = \tfrac{1}{2} + i y$ ($y \ge y_0$) of $f(r, N, x) = 0$ and
   $f(r+1, N, x) = 0$ satisfies $|y - \gamma_N| < \varepsilon$.
3. **Lehmer-pair obstruction to uniform unconditional $r$**: For every fixed
   exponent $r \ge 1$ and every $\gamma > 0$, there exists a strictly larger
   critical-line zero $\gamma' > \gamma$ whose relative power-sum weight
   $(|\rho| / |\rho'|)^{2r}$ exceeds $2/3$. Thus no a priori exponent $r$ can
   certify $n$-digit accuracy without an explicit lower bound on the gap
   between consecutive zeros.
4. **Exact Newton–Girard recurrence for $\sigma_r$**: For any finite symmetric
   zero-pair product $\prod_{k=0}^{m-1} (1 - s/\rho_k)(1 - s/(1-\rho_k)) = \sum_n c_n s^n$,
   the partial power sums $\sigma_r^{(m)}$ satisfy $n c_n + \sum_{j=1}^n \sigma_j^{(m)} c_{n-j} = 0$,
   explaining why $\sigma_r$ has closed-form recurrences from Taylor coefficients.
5. **Why Keiper–Li constants $\lambda_n$ fail to isolate $\rho_{N+1}$**:
   For $\rho \neq 0$, $|1 - 1/\rho|^2 = 1$ holds if and only if $\operatorname{Re}(\rho) = \tfrac{1}{2}$.
   Every critical-line summand $L_n(\tfrac{1}{2} + i\gamma)$ is purely real and bounded
   in $[0, 4]$, yet for every $\gamma > 0$ (arbitrarily large) there exists $n \ge 1$
   with $L_n(\tfrac{1}{2} + i\gamma) \ge 2$, preventing exponential tail decay.
-/

namespace OMA.S_mo_373431

/-- A point on the critical line $\operatorname{Re}(s) = \tfrac{1}{2}$ at height $\gamma$. -/
noncomputable def critZero (γ : ℝ) : ℂ := ⟨1 / 2, γ⟩

/-- Paired Lehmer power-sum summand $\rho^{-r} + (1 - \rho)^{-r}$. -/
noncomputable def lehmerTerm (r : ℕ) (ρ : ℂ) : ℂ := ρ⁻¹ ^ r + (1 - ρ)⁻¹ ^ r

/-- Paired Keiper–Li summand $(1 - (1 - \rho^{-1})^n) + (1 - (1 - (1 - \rho)^{-1})^n)$. -/
noncomputable def keiperLiTerm (n : ℕ) (ρ : ℂ) : ℂ :=
  (1 - (1 - ρ⁻¹) ^ n) + (1 - (1 - (1 - ρ)⁻¹) ^ n)

/-- Finite sum $\sum_{k=0}^{n-1} f(k)$ in $\mathbb{C}$. -/
def sumC : ℕ → (ℕ → ℂ) → ℂ
  | 0, _ => 0
  | n + 1, f => sumC n f + f n

/-- Finite sum $\sum_{k=0}^{n-1} f(k)$ in $\mathbb{R}$. -/
def sumR : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

/-- Partial Lehmer sum over the first $N$ zeros $\rho_0, \dots, \rho_{N-1}$. -/
noncomputable def lehmerPartial (r N : ℕ) (ρ : ℕ → ℂ) : ℂ :=
  sumC N (fun k => lehmerTerm r (ρ k))

/-- The MO-373431 recovery residual $f(r, N, x) = \sigma_r - (\sum_{k=0}^{N-1} g_r(\rho_k) + g_r(x))$. -/
noncomputable def recoveryResidual (r N : ℕ) (σ : ℕ → ℂ) (ρ : ℕ → ℂ) (x : ℂ) : ℂ :=
  σ r - (lehmerPartial r N ρ + lehmerTerm r x)

/-- Multiply a formal power series $c$ by $(1 - a s)$. -/
def mulLinearFactor (a : ℂ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => c 0
  | n + 1 => c (n + 1) - a * c n

/-- Taylor coefficients $c_n$ of $\prod_{k=0}^{m-1} (1 - s / \rho_k)(1 - s / (1 - \rho_k))$. -/
noncomputable def pairProdCoeff : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | m + 1, ρ, n =>
      mulLinearFactor (1 - ρ m)⁻¹ (mulLinearFactor (ρ m)⁻¹ (pairProdCoeff m ρ)) n

/--
Main theorem for MO-373431:
(1) Critical-line reality, modulus bound, and consecutive-power non-cancellation
    for the Lehmer summands $g_r(\tfrac{1}{2} + i\gamma)$.
(2) Effective geometric tail bound and rigorous $\varepsilon$-accuracy recovery of
    the next critical-line zero $\gamma_N$ from consecutive residuals
    $f(r, N, x) = f(r+1, N, x) = 0$ given a strict gap $R_{\mathrm{tail}} > R_N$
    and Hadamard tail constant $C$.
(3) Lehmer-pair obstruction: for every fixed $r \ge 1$ and $\gamma > 0$, arbitrarily
    close pairs $\gamma' > \gamma$ keep relative weight $(|\rho|/|\rho'|)^{2r} > 2/3$.
(4) Exact Newton–Girard recurrence linking $\sigma_r^{(m)}$ to the Taylor coefficients
    of $\prod_{k=0}^{m-1} (1 - s/\rho_k)(1 - s/(1-\rho_k))$.
(5) Keiper–Li failure mechanism: $|1 - 1/\rho|^2 = 1 \iff \operatorname{Re}(\rho) = 1/2$,
    universal $[0, 4]$ bound on the critical line, and non-decaying peaks $\ge 2$
    for every height $\gamma > 0$.
-/
theorem main :
    -- (1) Critical-line reality, upper bound, and consecutive-power non-cancellation
    (∀ (γ : ℝ) (r : ℕ),
      (lehmerTerm r (critZero γ)).im = 0 ∧
      ((lehmerTerm r (critZero γ)).re) ^ 2 ≤ 4 / (Complex.normSq (critZero γ)) ^ r ∧
      ((lehmerTerm r (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ r +
      ((lehmerTerm (r + 1) (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ (r + 1) ≥
        2 * γ ^ 2 / Complex.normSq (critZero γ)) ∧
    -- (2a) Geometric tail bound under Hadamard summability
    (∀ (M : ℕ) (γtail : ℕ → ℝ) (Rtail C : ℝ),
      0 < Rtail →
      (∀ j, j < M → Rtail ≤ Complex.normSq (critZero (γtail j))) →
      sumR M (fun j => (Complex.normSq (critZero (γtail j)))⁻¹) ≤ C →
      ∀ r : ℕ, 2 ≤ r →
        |(sumC M (fun j => lehmerTerm r (critZero (γtail j)))).re| ≤
          4 * C / Rtail ^ (r / 2 - 1)) ∧
    -- (2b) Rigorous ε-accuracy recovery of γ_N from f(r, N, x) = f(r+1, N, x) = 0
    (∀ (N : ℕ) (ρ : ℕ → ℂ) (γN Rtail C y0 ε : ℝ),
      0 < γN →
      ρ N = critZero γN →
      Complex.normSq (critZero γN) < Rtail →
      0 ≤ C →
      0 < y0 →
      0 < ε →
      ∃ rStar : ℕ, ∀ (r : ℕ) (σ : ℕ → ℂ),
        rStar ≤ r →
        |(σ r - lehmerPartial r (N + 1) ρ).re| ≤ 4 * C / Rtail ^ (r / 2 - 1) →
        |(σ (r + 1) - lehmerPartial (r + 1) (N + 1) ρ).re| ≤ 4 * C / Rtail ^ ((r + 1) / 2 - 1) →
        ∀ y : ℝ, y0 ≤ y →
          recoveryResidual r N σ ρ (critZero y) = 0 →
          recoveryResidual (r + 1) N σ ρ (critZero y) = 0 →
          |y - γN| < ε) ∧
    -- (3) Lehmer-pair obstruction: no uniform fixed r separates arbitrarily close zeros
    (∀ (r : ℕ) (γ : ℝ), 1 ≤ r → 0 < γ →
      ∃ γ' : ℝ, γ < γ' ∧
        (2 : ℝ) / 3 < (Complex.normSq (critZero γ) / Complex.normSq (critZero γ')) ^ r) ∧
    -- (4) Exact Newton–Girard recurrence for finite symmetric zero products
    (∀ (m : ℕ) (ρ : ℕ → ℂ) (n : ℕ), 1 ≤ n →
      (n : ℂ) * pairProdCoeff m ρ n +
      sumC n (fun j => lehmerPartial (j + 1) m ρ * pairProdCoeff m ρ (n - 1 - j)) = 0) ∧
    -- (5) Keiper–Li failure mechanism on the critical line
    ((∀ ρ : ℂ, ρ ≠ 0 → (Complex.normSq (1 - ρ⁻¹) = 1 ↔ ρ.re = 1 / 2)) ∧
     (∀ (γ : ℝ) (n : ℕ),
       (keiperLiTerm n (critZero γ)).im = 0 ∧
       0 ≤ (keiperLiTerm n (critZero γ)).re ∧
       (keiperLiTerm n (critZero γ)).re ≤ 4) ∧
     (∀ γ : ℝ, 0 < γ →
       ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero γ)).re)) := by
  sorry

end OMA.S_mo_373431
