import Mathlib.Data.Real.Basic

/-!
# Irreducible factors of the A-polynomial

Source: https://mathoverflow.net/questions/440213 (last comment on the question).

The question asks whether there exists a knot whose A-polynomial has an irreducible factor
that is not invariant (up to multiplication by a monomial) under $(L, M) \mapsto (L^{-1}, M^{-1})$.
The last comment gives an explicit algebraic example of a Laurent polynomial
$P(L, M) = Q(L, M) \, Q(L^{-1}, M^{-1})$ with $Q(L, M) = L + L M + M^2$ that is invariant
under $(L, M) \mapsto (L^{-1}, M^{-1})$ while its factor $Q(L, M)$ is not invariant up to
any monomial $c L^a M^b$.

We formalize this example over $\mathbb{R}$:
1. $P(L^{-1}, M^{-1}) = P(L, M)$ for all nonzero $L, M \in \mathbb{R}$.
2. There do not exist $c \in \mathbb{R}$ and $a, b \in \mathbb{Z}$ such that
   $Q(L^{-1}, M^{-1}) = c L^a M^b Q(L, M)$ for all nonzero $L, M \in \mathbb{R}$.

Conventions: $Q(L, M) = L + L M + M^2$ and $P(L, M) = Q(L, M) Q(L^{-1}, M^{-1})$ on `ℝ`.

Credit: @yhay81

Not stated here: whether such a non-invariant irreducible factor occurs for the actual
A-polynomial of some knot $K \subset S^3$ (the open question in the thread).
-/

namespace OMA.S_mo_440213

def Q (L M : ℝ) : ℝ := L + L * M + M ^ 2

noncomputable def P (L M : ℝ) : ℝ := Q L M * Q L⁻¹ M⁻¹

theorem main :
    (∀ L M : ℝ, L ≠ 0 → M ≠ 0 → P L⁻¹ M⁻¹ = P L M) ∧
    ¬ ∃ (c : ℝ) (a b : ℤ), ∀ L M : ℝ, L ≠ 0 → M ≠ 0 →
      Q L⁻¹ M⁻¹ = c * L ^ a * M ^ b * Q L M := by
  sorry

end OMA.S_mo_440213
