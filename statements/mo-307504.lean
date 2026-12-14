import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic

/-!
# Convexity of the configuration space of distinct $n$-tuples in $\mathbb{R}^d$

Source: https://mathoverflow.net/questions/307504 (comment 0 on the question).
Credit: @yhay81

The comment defines $\Omega \subset (\mathbb{R}^d)^n$ as the set of $n$-tuples
$(x_1, \dots, x_n)$ with $x_i \ne x_j$ for all $i \ne j$, and claims that $\Omega$ is open
and convex. Here we state the convexity claim for all $n \ge 2$ and $d \ge 1$ (so that
refuting it disproves the comment's claim).

Not stated here: the openness of $\Omega$ and the $2$-Wasserstein energy minimization
reference request in the question.
-/

namespace OMA.S_mo_307504

theorem main :
    ∀ (n d : ℕ), 2 ≤ n → 1 ≤ d →
      Convex ℝ {x : Fin n → Fin d → ℝ | Function.Injective x} := by
  sorry

end OMA.S_mo_307504
