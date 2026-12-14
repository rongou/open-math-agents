import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# What are the limits of what the theory of time-scale calculus can capture?

Source: https://mathoverflow.net/questions/431153 (question body).

The question discusses Hilger's time-scale calculus (calculus on measure chains), which unifies
the continuous derivative on $\mathbb{R}$ and the forward difference operator on $\mathbb{Z}$
into a single delta derivative on a time scale $\mathbb{T} \subseteq \mathbb{R}$.

We formalize the unified time-scale (delta) derivative rules at a point $t \in \mathbb{T}$
with forward jump $\sigma \ge t$:
- if $t < \sigma$ (right-scattered), $f^\Delta(t) = (f(\sigma) - f(t)) / (\sigma - t)$;
- if $\sigma = t$ (right-dense), $f^\Delta(t)$ is the derivative within $\mathbb{T}$ at $t$.

We state that for any $T \subseteq \mathbb{R}$, $t \le \sigma$, and functions $f, g : \mathbb{R} \to \mathbb{R}$
having delta derivatives $f', g'$ at $(t, \sigma)$:
1. Sum rule: $(f + g)^\Delta(t) = f' + g'$.
2. Time-scale product rule (both symmetric forms):
   $(f \cdot g)^\Delta(t) = f' g(t) + f(\sigma) g'$ and
   $(f \cdot g)^\Delta(t) = f(t) g' + f' g(\sigma)$.

Conventions: `HasDeltaDerivAt T f f' t σ` encodes both the right-scattered difference
quotient and the right-dense `HasDerivWithinAt f f' T t`.

Credit: @yhay81

Not stated here: the open question of which dynamical-systems theorems (such as
Hartman-Grobman) cannot be proved uniformly across all time scales without case analysis.
-/

namespace OMA.S_mo_431153

def HasDeltaDerivAt (T : Set ℝ) (f : ℝ → ℝ) (f' t σ : ℝ) : Prop :=
  if t < σ then f' = (f σ - f t) / (σ - t) else HasDerivWithinAt f f' T t

theorem main :
    ∀ (T : Set ℝ) (t σ : ℝ), t ≤ σ →
    ∀ (f g : ℝ → ℝ) (f' g' : ℝ),
      HasDeltaDerivAt T f f' t σ →
      HasDeltaDerivAt T g g' t σ →
      HasDeltaDerivAt T (fun x => f x + g x) (f' + g') t σ ∧
      HasDeltaDerivAt T (fun x => f x * g x) (f' * g t + f σ * g') t σ ∧
      HasDeltaDerivAt T (fun x => f x * g x) (f t * g' + f' * g σ) t σ := by
  sorry

end OMA.S_mo_431153
