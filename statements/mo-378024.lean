import Mathlib.Tactic.Ring

/-!
# Formalization of MathOverflow 378024: Upper Bounds for the Degree of Chow Varieties

This statement formalizes the core algebraic-geometric and combinatorial bounds governing
$\mathrm{Chow}(n, k, d) \subseteq \mathbb{P}(H^0(\mathcal{O}_G(d)))$ where
$G = \mathrm{Gr}(k + 1, n + 1) \cong \mathrm{Gr}(n - k, n + 1)$ is the Grassmannian under
the Plücker embedding:

1. **Exact Weyl / Hodge Postulation Formula for $h^0(\mathcal{O}_G(d))$**:
   For $G = \mathrm{Gr}(r, r + s)$ ($r = k + 1, s = n - k$),
   $$h^0(\mathcal{O}_G(d)) = \frac{\prod_{i=0}^{r-1} \prod_{j=0}^{s-1} (d + i + j + 1)}{\prod_{i=0}^{r-1} \prod_{j=0}^{s-1} (i + j + 1)},$$
   satisfying primal-dual symmetry ($r \leftrightarrow s$), $h^0(\mathcal{O}_G(0)) = 1$,
   $h^0(\mathcal{O}_G(1)) = \binom{r+s}{r}$, $h^0(\mathcal{O}_{\mathbb{P}^s}(d)) = \binom{s+d}{d}$,
   and $h^0(\mathcal{O}_{\mathrm{Gr}(2,4)}(2)) = 20$ (the Klein quadric).
2. **Plücker Ambient-Dimension Upper Bound**:
   For all $r, s \ge 1$ and $d \ge 0$,
   $$h^0(\mathcal{O}_{\mathrm{Gr}(r, r+s)}(d)) \le \binom{\binom{r+s}{r} + d - 1}{d} \le \binom{\binom{r+s}{r} + d}{d},$$
   verifying the Plücker ambient bound $\lambda_{\mathrm{Pl\ddot{u}ck}}(n, k, d) = \binom{\binom{n+1}{n-k} + d}{d} - 1$
   and its exact coincidence with Catanese's $\lambda_{\mathrm{Cat}}(n, k, 1) = \binom{n+1}{k+1} - 1$ at $d = 1$.
3. **Exact Schubert Degree of $\mathrm{Chow}(n, k, 1) = \mathrm{Gr}(k + 1, n + 1)$**:
   $$\deg \mathrm{Gr}(r, r + s) = \frac{(rs)!}{\prod_{i=0}^{r-1} \prod_{j=0}^{s-1} (i + j + 1)},$$
   with primal-dual symmetry, $\deg \mathbb{P}^s = 1$, the exact Catalan formula
   $\deg \mathrm{Gr}(2, s + 2) = \frac{1}{s + 1} \binom{2s}{s}$, and exact values
   $\deg \mathrm{Gr}(2, 4) = 2$, $\deg \mathrm{Gr}(2, 5) = 5$, $\deg \mathrm{Gr}(2, 6) = 14$.
4. **Singly-Exponential and Factorial Upper Bounds on $\deg \mathrm{Gr}(r, r + s)$**:
   $\deg \mathrm{Gr}(2, s + 2) \le 4^s$ and $\deg \mathrm{Gr}(r, r + s) \le (rs)! \le (rs)^{rs}$.
5. **Doubly-Exponential Explosion of Catanese's Bound vs. Grassmannian Degree Separation**:
   For middle-dimension cycles ($n = 2m - 1, k = m - 1, d = 1$), Catanese's bound satisfies
   $3^{\lambda_{\mathrm{Cat}}(2m-1, m-1, 1)} \ge 3^{2^m - 1}$, strictly exceeding
   $\deg \mathrm{Gr}(m, 2m)$ for all $m \ge 10$.
-/

namespace OMA.S_mo_378024

/-- Standard binomial coefficient $\binom{n}{k}$ defined by Pascal's recursion. -/
def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Standard factorial $n!$. -/
def natFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Product `f 0 * f 1 * ... * f (n - 1)` in `ℕ`. -/
def natProd : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, f => natProd n f * f n

/-- Hook-length denominator $\prod_{i=0}^{r-1} \prod_{j=0}^{s-1} (i + j + 1)$ of the
$r \times s$ rectangle. -/
def hookProd (r s : ℕ) : ℕ :=
  natProd r fun i => natProd s fun j => i + j + 1

/-- Weyl numerator $\prod_{i=0}^{r-1} \prod_{j=0}^{s-1} (d + i + j + 1)$ for
$H^0(\mathcal{O}_{\mathrm{Gr}(r, r+s)}(d))$. -/
def weylNum (r s d : ℕ) : ℕ :=
  natProd r fun i => natProd s fun j => d + i + j + 1

/-- Exact dimension $h^0(\mathcal{O}_{\mathrm{Gr}(r, r+s)}(d))$ via the Weyl / Hodge formula. -/
def grassmannH0 (r s d : ℕ) : ℚ :=
  (weylNum r s d : ℚ) / (hookProd r s : ℚ)

/-- Exact degree $\deg \mathrm{Gr}(r, r + s)$ under the Plücker embedding via Schubert's formula. -/
def grassmannDeg (r s : ℕ) : ℚ :=
  (natFact (r * s) : ℚ) / (hookProd r s : ℚ)

/-- Catanese's Theorem (1.30) ambient dimension bound $\lambda_{\mathrm{Cat}}(n, k, d) =
\binom{\binom{n+d}{d}}{k+1} - 1$. -/
def cataneseLambda (n k d : ℕ) : ℕ :=
  binom (binom (n + d) d) (k + 1) - 1

/-- Plücker ambient dimension bound $\lambda_{\mathrm{Pl\ddot{u}ck}}(n, k, d) =
\binom{\binom{n+1}{n-k} + d}{d} - 1$. -/
def pluckerLambda (n k d : ℕ) : ℕ :=
  binom (binom (n + 1) (n - k) + d) d - 1

/-- Sharp Plücker ambient dimension bound $\binom{\binom{n+1}{n-k} + d - 1}{d} - 1$. -/
def sharpPluckerLambda (n k d : ℕ) : ℕ :=
  binom (binom (n + 1) (n - k) + d - 1) d - 1

theorem main :
    -- (1) Exact Weyl / Hodge dimension formula and primal-dual symmetry
    ((∀ r s d, grassmannH0 r s d = grassmannH0 s r d) ∧
      (∀ r s, grassmannH0 r s 0 = 1) ∧
      (∀ r s, grassmannH0 r s 1 = (binom (r + s) r : ℚ)) ∧
      (∀ s d, grassmannH0 1 s d = (binom (s + d) d : ℚ)) ∧
      (∀ r d, grassmannH0 r 1 d = (binom (r + d) d : ℚ)) ∧
      grassmannH0 2 2 2 = 20) ∧
    -- (2) Plücker ambient-dimension upper bound and d = 1 coincidence with Catanese's lambda
    ((∀ r s d, 1 ≤ r → 1 ≤ s → grassmannH0 r s d ≤ (binom (binom (r + s) r + d - 1) d : ℚ)) ∧
      (∀ n k d, k < n → grassmannH0 (k + 1) (n - k) d ≤ (pluckerLambda n k d + 1 : ℚ)) ∧
      (∀ n k, k < n →
        cataneseLambda n k 1 = binom (n + 1) (k + 1) - 1 ∧
        cataneseLambda n k 1 = sharpPluckerLambda n k 1)) ∧
    -- (3) Exact Schubert degree of Grassmannians (Chow(n, k, 1))
    ((∀ r s, grassmannDeg r s = grassmannDeg s r) ∧
      (∀ s, grassmannDeg 1 s = 1) ∧
      (∀ r, grassmannDeg r 1 = 1) ∧
      (∀ s, grassmannDeg 2 s * (s + 1 : ℚ) = (binom (2 * s) s : ℚ)) ∧
      (grassmannDeg 2 2 = 2 ∧ grassmannDeg 2 3 = 5 ∧ grassmannDeg 2 4 = 14)) ∧
    -- (4) Singly-exponential bound for lines and factorial upper bound for all Grassmannians
    ((∀ s, grassmannDeg 2 s ≤ (4 ^ s : ℚ)) ∧
      (∀ r s, grassmannDeg r s ≤ (natFact (r * s) : ℚ)) ∧
      (∀ r s, (natFact (r * s) : ℚ) ≤ ((r * s) ^ (r * s) : ℚ))) ∧
    -- (5) Doubly-exponential explosion of Catanese's bound vs. Grassmannian degree separation
    ((∀ m, 1 ≤ m → 2 ^ m ≤ binom (2 * m) m) ∧
      (∀ m, 1 ≤ m → 3 ^ (2 ^ m - 1) ≤ 3 ^ cataneseLambda (2 * m - 1) (m - 1) 1) ∧
      (∀ m, 10 ≤ m → grassmannDeg m m < (3 ^ cataneseLambda (2 * m - 1) (m - 1) 1 : ℚ))) := by
  sorry

end OMA.S_mo_378024
