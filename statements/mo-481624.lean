import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Compact-open vs. C^∞ topology on holomorphic functions via Cauchy's derivative estimates
Source: https://mathoverflow.net/questions/481624
Credit: @yhay81

Addressing Question 1 (and Comment 5) of MO 481624 on the topology of the space of
holomorphic functions on an open set $U \subseteq \mathbb{C}$: the $C^\infty$-topology
(uniform convergence of all derivatives on compact subsets) coincides with the
compact-open topology (uniform convergence on compact subsets).
1. **Cauchy's derivative estimate:** if $f : \mathbb{C} \to \mathbb{C}$ is differentiable
   on $\overline{B}(c, R)$ ($R > 0$) and $\|f(z)\| \le M$ on $\partial B(c, R)$, then
   $\|f^{(n)}(c)\| \le n!\, M / R^n$ for every $n \in \mathbb{N}$.
2. **Uniform convergence of all derivatives on compact sets:** if $U \subseteq \mathbb{C}$
   is open and holomorphic functions $f_k : U \to \mathbb{C}$ converge uniformly on every
   compact subset of $U$ to a holomorphic function $g$, then for every $n \in \mathbb{N}$
   the $n$-th derivatives $f_k^{(n)}$ converge uniformly on every compact subset $K \subseteq U$
   to $g^{(n)}$.
-/
namespace OMA.S_mo_481624

theorem main :
    (∀ (c : ℂ) (R M : ℝ) (f : ℂ → ℂ) (n : ℕ),
      0 < R → DifferentiableOn ℂ f (Metric.closedBall c R) →
      (∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) →
      ‖iteratedDeriv n f c‖ ≤ (n.factorial : ℝ) * M / R ^ n) ∧
    (∀ (U : Set ℂ) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
      IsOpen U → (∀ k, DifferentiableOn ℂ (f k) U) → DifferentiableOn ℂ g U →
      (∀ L : Set ℂ, IsCompact L → L ⊆ U → TendstoUniformlyOn f g Filter.atTop L) →
      ∀ (n : ℕ) (K : Set ℂ), IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun k => iteratedDeriv n (f k)) (iteratedDeriv n g) Filter.atTop K) := by
  sorry

end OMA.S_mo_481624
