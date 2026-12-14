import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite-order automorphisms of a 1-dimensional real vector space act by ±1

Source: https://mathoverflow.net/questions/146245 (comment on the unanswered question).
Credit: @yhay81

In the comments on the question, the commenter remarks that if a vector space (over $\mathbb{Q}$
or $\mathbb{R}$) is one-dimensional, then any finite-order linear automorphism acts by a real
root of unity, hence by $\pm 1$. This statement formalizes both facts over $\mathbb{R}$:
1. Every real root of unity is $\pm 1$: if $x \in \mathbb{R}$ and $x^n = 1$ for $n \neq 0$,
   then $x = 1$ or $x = -1$.
2. Every finite-order $\mathbb{R}$-linear automorphism $f : V \simeq_{\mathbb{R}} V$ of a
   $1$-dimensional real vector space $V$ satisfies either $f(v) = v$ for all $v \in V$ or
   $f(v) = -v$ for all $v \in V$.

Not stated here: the Lefschetz hyperplane theorem, cohomology of smooth complete intersections,
or preservation of ample classes on $H^2$.
-/

namespace OMA.S_mo_146245

/-- Every real root of unity is `1` or `-1`, and every finite-order `ℝ`-linear automorphism of a
1-dimensional real vector space acts as `id` or `-id`. -/
theorem main :
    (∀ (x : ℝ) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1 ∨ x = -1) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V], Module.finrank ℝ V = 1 →
      ∀ (f : V ≃ₗ[ℝ] V) (n : ℕ), n ≠ 0 → f ^ n = 1 →
        (∀ v : V, f v = v) ∨ (∀ v : V, f v = -v)) := by
  sorry

end OMA.S_mo_146245
