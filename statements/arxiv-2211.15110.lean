import Mathlib

/-!
# A trigonometric inequality for elementary symmetric polynomials

Source: https://arxiv.org/abs/2211.15110, inequality (1.7), the algebraic core of Theorem 1.3
(Yong Huang, Qinfeng Li, Qiuqi Li and Ruofei Yao, "On Laplacian eigenvalue equation with
constant Neumann boundary data")

Let n ≥ 2 and a_1 ≥ a_2 ≥ ... ≥ a_n > 0, and let σ_k be the k-th elementary symmetric
polynomial in a_1, ..., a_n. Then

  ∑_{i=2}^{n} 2^(n-1) π σ_n / (a_1 a_i) · 1 / tan((π/2) a_i / a_1) + 2^(n+1) σ_(n-2)
    ≥ ((n-1)/n) 2^n σ_(n-1)^2 / σ_n.

The paper shows that its Theorem 1.3 (among rectangular boxes, the limit of the boundary
integral of the solution of the Neumann eigenvalue problem is at least (n-1)/n times the
isoperimetric ratio, with equality only for cubes) is equivalent to this inequality, and
proves it in Section 4.

Modelling notes: the numbers a_1, ..., a_n are a function `a : Fin n → ℝ`, with a_1 being
`a 0` and the ordering expressed by `Antitone a`; the indices i = 2, ..., n are the `i : Fin n`
with `0 < i.val`. σ_k is the sum over all k-element subsets of the product of the entries.
Only the inequality is stated; the paper's equality clause (equality exactly when all a_i
are equal) is omitted. The paper's open question (whether the limit equals the isoperimetric
quantity for general domains) is not what is stated here.
-/

namespace OMA.S_arxiv_2211_15110

/-- The `k`-th elementary symmetric polynomial of the numbers `a 0, ..., a (n-1)`. -/
noncomputable def sigma {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, a i

theorem main : ∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
        2 ^ (n - 1) * Real.pi * (sigma a n / (a ⟨0, by omega⟩ * a i)) *
          (1 / Real.tan (Real.pi / 2 * (a i / a ⟨0, by omega⟩)))) +
      2 ^ (n + 1) * sigma a (n - 2) ≥
    ((n : ℝ) - 1) / n * 2 ^ n * (sigma a (n - 1) ^ 2 / sigma a n) := by
  sorry

end OMA.S_arxiv_2211_15110
