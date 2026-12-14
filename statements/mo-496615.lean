import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Integration by Parts for Functional Itô Calculus (mo-496615)

We formalize Bruno Dupire's Functional Itô Calculus and establish the exact
integration-by-parts formula for the horizontal (time) derivative $\Delta_t$
alongside the vertical (space) derivative $\Delta_x$, answering MathOverflow
question `mo-496615`:

1. **Continuous-time Dupire functional derivatives and exact Leibniz rules**:
   Using the concrete vertical perturbation $X_t^h(s)$ ($X_t(s)$ for $s \neq t$,
   $X_t(t) + h$ at $s = t$) and horizontal extension $X_{t,\delta}(s)$
   ($X_t(s)$ for $s \le t$, $X_t(t)$ for $s > t$), we define $\Delta_x f$,
   $\Delta_{xx} f$, and $\Delta_t f$ via `deriv` and `derivWithin` on
   $(0, \infty)$ and prove the exact product rules for $\Delta_x(fg)$,
   $\Delta_{xx}(fg)$, and (for non-anticipative functionals) $\Delta_t(fg)$.
2. **Concrete evaluations on state and path-dependent functionals**:
   We compute $\Delta_x$, $\Delta_{xx}$, and $\Delta_t$ explicitly for general
   state functionals $f(t, X) = \phi(t, X(t))$ and for the genuinely
   path-dependent delayed functional $f(t, X) = X(t - a)$ ($a > 0$), where
   $\Delta_x = \Delta_{xx} = 0$ while $\Delta_t = X'(t - a)$.
3. **Exact discrete Functional Itô formula and martingale vanishing**:
   On the concrete $N$-step symmetric random walk of step size $h > 0$ (where
   quadratic variation is $d\langle x \rangle_k = h^2$), every non-anticipative
   functional $F$ satisfies the exact pathwise Functional Itô formula with zero
   remainder, and the forward Itô integral has exact zero expectation over all
   $2^N$ paths.
4. **Exact backward Itô integral and $\Delta_x$ integration by parts**:
   We prove Dupire's exact pathwise backward-to-forward relation, the
   martingale identity
   $\mathbb{E}[\delta(H)] = \mathbb{E}[\sum_k \Delta_x^{\mathrm{disc}} H \cdot h^2]$,
   and the resulting $\Delta_x$ integration-by-parts formula for $H = f \cdot g$.
5. **Exact $\Delta_t$ integration-by-parts formula**:
   Combining the Functional Itô formula for $f \cdot g$ with the horizontal and
   second-order vertical Leibniz rules yields the exact martingale
   integration-by-parts formula for $\Delta_t$ with respect to $d\langle x\rangle$,
   exhibiting the boundary term $\mathbb{E}[f(X_T)g(X_T) - f(X_0)g(X_0)]$, the
   minus sign on $\mathbb{E}[\sum_k f(X_{t_k,\Delta t}) \Delta_t g \cdot h^2]$,
   and the exact second-order Itô correction $-\frac{1}{2}\mathbb{E}[\sum_k \Delta_{xx}(fg) \cdot h^2]$.
-/

namespace OMA.S_mo_496615

open scoped BigOperators

/-- Vertical perturbation $X_t^h$: bumps the path $X$ at the current time $t$ by $h$
and leaves all $s \neq t$ unchanged. -/
noncomputable def vertPert (t : ℝ) (X : ℝ → ℝ) (h : ℝ) (s : ℝ) : ℝ :=
  if s = t then X t + h else X s

/-- Horizontal extension $X_{t,\delta}$: agrees with $X$ on $(-\infty, t]$ and is
frozen constantly at $X(t)$ for $s > t$. -/
noncomputable def horizExt (t : ℝ) (X : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ t then X s else X t

/-- Non-anticipativity of a continuous-time path functional: $f(t, X)$ depends
only on the path restriction $X|_{(-\infty, t]}$. -/
def IsContNonAnticipative (f : ℝ → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ t X Y, (∀ s ≤ t, X s = Y s) → f t X = f t Y

/-- Dupire vertical (space) derivative
$\Delta_x f(X_t) = \lim_{h \to 0} \frac{f(X_t^h) - f(X_t)}{h}$. -/
noncomputable def dupireDx (f : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ) : ℝ :=
  deriv (fun h => f t (vertPert t X h)) 0

/-- Dupire second vertical derivative
$\Delta_{xx} f(X_t) = \lim_{h \to 0} \frac{\Delta_x f(X_t^h) - \Delta_x f(X_t)}{h}$. -/
noncomputable def dupireDxx (f : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ) : ℝ :=
  deriv (fun h => dupireDx f t (vertPert t X h)) 0

/-- Dupire horizontal (time) derivative
$\Delta_t f(X_t) = \lim_{\delta \to 0^+} \frac{f(X_{t,\delta}) - f(X_t)}{\delta}$. -/
noncomputable def dupireDt (f : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ) : ℝ :=
  derivWithin (fun δ => f (t + δ) (horizExt t X)) (Set.Ioi 0) 0

/-- Pointwise product of two path functionals. -/
def prodFunc (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ) : ℝ :=
  f t X * g t X

/-- State-dependent (Markovian) functional $f(t, X) = \phi(t, X(t))$. -/
def stateFunc (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ) : ℝ :=
  φ t (X t)

/-- Truly path-dependent delayed functional $f(t, X) = X(t - a)$. -/
def delayFunc (a : ℝ) (t : ℝ) (X : ℝ → ℝ) : ℝ :=
  X (t - a)

/-- Non-anticipativity of a discrete path functional: $F(k, x)$ depends only on
the path prefix $x(0), \dots, x(k)$. -/
def IsNonAnticipative (F : ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ k x y, (∀ j ≤ k, x j = y j) → F k x = F k y

/-- Concrete symmetric random walk path of step size $h$ driven by bit sequence $\omega$. -/
def rwVal (h : ℝ) (ω : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | k + 1 => rwVal h ω k + if ω k then h else -h

/-- Step increment $\Delta x_k(\omega) = x_{k+1} - x_k \in \{+h, -h\}$. -/
def rwInc (h : ℝ) (ω : ℕ → Bool) (k : ℕ) : ℝ :=
  if ω k then h else -h

/-- Discrete horizontal extension of path $x$ from step $k$ to $k + 1$
(frozen at $x(k)$ for $j > k$). -/
def dHorizExt (k : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ k then x j else x k

/-- Discrete vertical step extension of path $x$ from step $k$ to $k + 1$
with jump $\delta \in \{+h, -h\}$. -/
def dStepExt (k : ℕ) (x : ℕ → ℝ) (δ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ k then x j else x k + δ

/-- Discrete Dupire horizontal derivative at step $k$ with $\Delta t = h^2$:
$\Delta_t^{\mathrm{disc}} F(k, x) = (F(k+1, x_{k,\mathrm{flat}}) - F(k, x)) / h^2$. -/
noncomputable def dDupireDt (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (F (k + 1) (dHorizExt k x) - F k x) / (h ^ 2)

/-- Discrete Dupire vertical derivative at step $k$:
$\Delta_x^{\mathrm{disc}} F(k, x) = (F(k+1, x_k^{+h}) - F(k+1, x_k^{-h})) / (2h)$. -/
noncomputable def dDupireDx (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (F (k + 1) (dStepExt k x h) - F (k + 1) (dStepExt k x (-h))) / (2 * h)

/-- Discrete Dupire second vertical derivative at step $k$:
$\Delta_{xx}^{\mathrm{disc}} F(k, x) = (F(k+1, x_k^{+h}) - 2 F(k+1, x_{k,\mathrm{flat}}) + F(k+1, x_k^{-h})) / h^2$. -/
noncomputable def dDupireDxx (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (F (k + 1) (dStepExt k x h) - 2 * F (k + 1) (dHorizExt k x) +
    F (k + 1) (dStepExt k x (-h))) / (h ^ 2)

/-- Symmetric vertical average $\bar{F}(k, x) = \frac{1}{2}(F(k+1, x_k^{+h}) + F(k+1, x_k^{-h}))$. -/
noncomputable def dVertAvg (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (F (k + 1) (dStepExt k x h) + F (k + 1) (dStepExt k x (-h))) / 2

/-- Discrete pointwise product of two functionals. -/
def dProd (f g : ℕ → (ℕ → ℝ) → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  f k x * g k x

/-- Discrete forward Itô integral $\sum_{k=0}^{N-1} H(k+1, x_{k,\mathrm{flat}}) \Delta x_k$. -/
def dForwardIto (N : ℕ) (h : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range N, H (k + 1) (dHorizExt k (rwVal h ω)) * rwInc h ω k

/-- Discrete backward Itô integral $\delta(H) = \sum_{k=0}^{N-1} H(k+1, x) \Delta x_k$. -/
def dBackwardIto (N : ℕ) (h : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range N, H (k + 1) (rwVal h ω) * rwInc h ω k

/-- Unnormalized expectation (sum over all $2^N$ symmetric random walk paths). -/
def rwExpectSum (N : ℕ) (Z : (ℕ → Bool) → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ N), Z (Nat.testBit m)

/-- Main theorem for `mo-496615`: continuous-time Dupire Leibniz rules, concrete
state and path-dependent evaluations, exact discrete Functional Itô formula,
exact backward Itô / $\Delta_x$ integration by parts, and the exact $\Delta_t$
integration-by-parts formula with respect to quadratic variation. -/
theorem main :
    -- (1) Continuous-time Dupire Leibniz rules for Δ_x, Δ_xx, and Δ_t
    (∀ (f g : ℝ → (ℝ → ℝ) → ℝ) (t : ℝ) (X : ℝ → ℝ),
      (DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0 →
        DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0 →
        dupireDx (prodFunc f g) t X =
          dupireDx f t X * g t X + f t X * dupireDx g t X) ∧
      ((∀ h, DifferentiableAt ℝ (fun u => f t (vertPert t (vertPert t X h) u)) 0) →
        (∀ h, DifferentiableAt ℝ (fun u => g t (vertPert t (vertPert t X h) u)) 0) →
        DifferentiableAt ℝ (fun h => f t (vertPert t X h)) 0 →
        DifferentiableAt ℝ (fun h => g t (vertPert t X h)) 0 →
        DifferentiableAt ℝ (fun h => dupireDx f t (vertPert t X h)) 0 →
        DifferentiableAt ℝ (fun h => dupireDx g t (vertPert t X h)) 0 →
        dupireDxx (prodFunc f g) t X =
          dupireDxx f t X * g t X +
          2 * (dupireDx f t X * dupireDx g t X) +
          f t X * dupireDxx g t X) ∧
      (IsContNonAnticipative f → IsContNonAnticipative g →
        DifferentiableWithinAt ℝ (fun δ => f (t + δ) (horizExt t X)) (Set.Ioi 0) 0 →
        DifferentiableWithinAt ℝ (fun δ => g (t + δ) (horizExt t X)) (Set.Ioi 0) 0 →
        dupireDt (prodFunc f g) t X =
          dupireDt f t X * g t X + f t X * dupireDt g t X)) ∧
    -- (2) Concrete evaluations on state functionals and genuinely path-dependent delayed functionals
    ((∀ (φ : ℝ → ℝ → ℝ) (t : ℝ) (X : ℝ → ℝ),
        dupireDx (stateFunc φ) t X = deriv (fun x => φ t x) (X t) ∧
        dupireDxx (stateFunc φ) t X =
          deriv (fun x => deriv (fun y => φ t y) x) (X t) ∧
        (∀ d : ℝ, HasDerivAt (fun s => φ s (X t)) d t →
          dupireDt (stateFunc φ) t X = d)) ∧
      (∀ (a t : ℝ) (X : ℝ → ℝ) (d : ℝ), 0 < a →
        HasDerivAt X d (t - a) →
        dupireDx (delayFunc a) t X = 0 ∧
        dupireDxx (delayFunc a) t X = 0 ∧
        dupireDt (delayFunc a) t X = d)) ∧
    -- (3) Exact discrete Functional Itô formula and martingale vanishing on the symmetric random walk
    (∀ (N : ℕ) (h : ℝ) (F : ℕ → (ℕ → ℝ) → ℝ), h ≠ 0 → IsNonAnticipative F →
      (∀ ω : ℕ → Bool,
        F N (rwVal h ω) - F 0 (rwVal h ω) =
          (∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) +
          (∑ k ∈ Finset.range N, dDupireDt h F k (rwVal h ω) * h ^ 2) +
          (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h F k (rwVal h ω) * h ^ 2)) ∧
      rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h F k (rwVal h ω) * rwInc h ω k) = 0) ∧
    -- (4) Exact Dupire backward Itô formula and Δ_x integration by parts
    (∀ (N : ℕ) (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ), h ≠ 0 →
      IsNonAnticipative f → IsNonAnticipative g →
      (∀ ω : ℕ → Bool,
        dBackwardIto N h f ω =
          dForwardIto N h f ω +
          (∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) +
          (1 / 2) * (∑ k ∈ Finset.range N, dDupireDxx h f k (rwVal h ω) * h ^ 2 * rwInc h ω k)) ∧
      rwExpectSum N (fun ω => dBackwardIto N h f ω) =
        rwExpectSum N (fun ω => ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * h ^ 2) ∧
      rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N, dDupireDx h f k (rwVal h ω) * dVertAvg h g k (rwVal h ω) * h ^ 2) =
        rwExpectSum N (fun ω => dBackwardIto N h (dProd f g) ω) -
        rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N, dVertAvg h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω) * h ^ 2)) ∧
    -- (5) Exact Δ_t integration-by-parts formula with respect to quadratic variation d⟨x⟩ = h^2
    (∀ (N : ℕ) (h : ℝ) (f g : ℕ → (ℕ → ℝ) → ℝ), h ≠ 0 →
      IsNonAnticipative f → IsNonAnticipative g →
      rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N, dDupireDt h f k (rwVal h ω) * g k (rwVal h ω) * h ^ 2) =
        rwExpectSum N (fun ω =>
          f N (rwVal h ω) * g N (rwVal h ω) - f 0 (rwVal h ω) * g 0 (rwVal h ω)) -
        rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N,
            f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDt h g k (rwVal h ω) * h ^ 2) -
        (1 / 2) * rwExpectSum N (fun ω =>
          ∑ k ∈ Finset.range N,
            (dDupireDxx h f k (rwVal h ω) * g (k + 1) (dHorizExt k (rwVal h ω)) +
             f (k + 1) (dHorizExt k (rwVal h ω)) * dDupireDxx h g k (rwVal h ω) +
             2 * (dDupireDx h f k (rwVal h ω) * dDupireDx h g k (rwVal h ω)) +
             (h ^ 2 / 2) * (dDupireDxx h f k (rwVal h ω) * dDupireDxx h g k (rwVal h ω))) * h ^ 2)) := by
  sorry

end OMA.S_mo_496615
