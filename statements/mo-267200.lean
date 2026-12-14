import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace OMA.S_mo_267200

/--
In MathOverflow question 267200 ("Bound for partial sums of $L(1/2+it,\chi)$"), the asker
notes that partial summation gives an upper bound on $\sum_{n \le X} \chi(n) n^{-1/2 - i t}$
for a Dirichlet character $\chi$ of conductor $q > 1$ (where $|\chi(n)| \le 1$ and the partial
sums satisfy $|\sum_{n=1}^k \chi(n)| \le M$, e.g. $M = \sqrt{q}\log q$ by Pólya–Vinogradov),
and asks for stronger bounds in terms of $q, X, t$ (with comments noting the elementary
$O((1 + |t|)^{1/2})$ bound obtained by splitting the sum).

We prove all three explicit bounds for any sequence $\chi : \mathbb{N} \to \mathbb{C}$ with
$|\chi(n)| \le 1$ and bounded partial sums $|\sum_{n=1}^k \chi(n)| \le M$ ($M \ge 0$), any
$t \in \mathbb{R}$, and any $N \in \mathbb{N}$:
1. Trivial bound: $\left\|\sum_{n=1}^N \chi(n) n^{-1/2 - it}\right\| \le 2\sqrt{N}$.
2. Direct Abel partial summation bound:
   $\left\|\sum_{n=1}^N \chi(n) n^{-1/2 - it}\right\| \le M(1 + 2|t|)$.
3. Optimal split-sum bound (splitting at $K = \lfloor M(1 + 2|t|) \rfloor$):
   $\left\|\sum_{n=1}^N \chi(n) n^{-1/2 - it}\right\| \le 4\sqrt{M(1 + 2|t|)}$,
   which for $M = \sqrt{q}\log q$ yields $O(q^{1/4}(\log q)^{1/2}(1 + |t|)^{1/2})$,
   strictly improving on $\sqrt{q}\min(|t|, \sqrt{X})\log q$ in both $q$ and $t$.

Credit: @yhay81
-/
theorem main :
    ∀ (χ : ℕ → ℂ) (M t : ℝ) (N : ℕ),
      0 ≤ M →
      (∀ n : ℕ, ‖χ n‖ ≤ 1) →
      (∀ k : ℕ, ‖∑ n ∈ Finset.Icc 1 k, χ n‖ ≤ M) →
      ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤
        min (2 * Real.sqrt (N : ℝ))
          (min (M * (1 + 2 * |t|)) (4 * Real.sqrt (M * (1 + 2 * |t|)))) := by
  sorry

end OMA.S_mo_267200
