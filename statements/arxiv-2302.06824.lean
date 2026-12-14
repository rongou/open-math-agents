import Mathlib

/-!
# Rank of the projected limit Gram matrix versus the stacked constraint matrix

Source: https://arxiv.org/abs/2302.06824, Lemma 2 (first assertion) (Kensuke Aishima, "Consistent
estimation with the use of orthogonal projections for a linear regression model with errors in
the variables").

Setting (24)–(25) and Assumption 4: C̄_upper is j × (n+ℓ) of full row rank j. P is (n+ℓ) × (n+ℓ−j)
with PᵀP = I and C̄_upper P = 0, so its columns are an orthonormal basis of the null space of
C̄_upper. S̄ = lim m⁻¹ C̄_lowerᵀ C̄_lower.
Lemma 2: rank(PᵀS̄P) = n − j is equivalent to rank([C̄_upper; S̄]) = n.

What is stated here:
- N = n + ℓ is an arbitrary natural number, U plays C̄_upper with rank U = j, P has N − j columns
  with PᵀP = 1 and UP = 0, and [U; S] is `fromRows U S`.
- S̄ is assumed positive semidefinite, as every limit of the Gram matrices m⁻¹C̄_lowerᵀC̄_lower
  is. The lemma is stated for every such S and every n ≥ j.
- The proof shows rank [U; S] = j + rank(PᵀSP).

Not stated: the second assertion (27) about the Ā-submatrix, the limit itself, and the
statistical consistency results.
-/

namespace OMA.S_arxiv_2302_06824

open Matrix

theorem main : ∀ (N j n : ℕ) (U : Matrix (Fin j) (Fin N) ℝ) (P : Matrix (Fin N) (Fin (N - j)) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ), j ≤ n → U.rank = j → Pᵀ * P = 1 → U * P = 0 → S.PosSemidef →
    ((Pᵀ * S * P).rank = n - j ↔ (fromRows U S).rank = n) := by
  sorry

end OMA.S_arxiv_2302_06824
