import Mathlib.Data.Int.Basic

/-!
# Dimensions of the instanton moduli space from Atiyah-Hitchin-Singer

Source: https://mathoverflow.net/questions/313094
Credit: @yhay81

For `SU(N)` Yang-Mills theory with topological charge `Q` on a closed connected oriented
`4`-manifold `X` with Euler characteristic `χ(X)` and signature `σ(X)`, the
Atiyah-Hitchin-Singer virtual dimension of the instanton moduli space is
`D = 4 N Q - (N^2 - 1) * (χ(X) + σ(X)) / 2`.

The question asks why `χ(X) + σ(X)` is always an even integer (making `D` an integer),
whether `D = 0` can occur, and (addressed in the discussion) whether `D < 0` can occur.

By Poincaré duality on a closed connected oriented `4`-manifold, `b_0 = b_4 = 1`,
`b_1 = b_3`, `b_2 = b_2^+ + b_2^-`, `χ = b_0 - b_1 + b_2 - b_3 + b_4`, and
`σ = b_2^+ - b_2^-`. We formalize:
1. `χ + σ = 2 * (1 - b_1 + b_2^+)` is always even, so `(χ + σ) / 2` is an exact integer
   and `D = 4 N Q - (N^2 - 1) * (1 - b_1 + b_2^+)` is always an integer.
2. For every `N ≥ 2`, `D = 0` is achieved by a simply connected `4`-manifold configuration
   (`b_1 = 0`, `b_2^- = 0`, `b_2^+ = 4N - 1`, corresponding to `#^{4N - 1} ℂP^2`) with
   positive topological charge `Q = N^2 - 1`.
3. For every `N ≥ 2` and every topological charge `Q : ℤ`, `D < 0` holds if and only if
   `4 N Q < (N^2 - 1) * (1 - b_1 + b_2^+)`, and for every bound `M : ℤ` there exists a
   simply connected configuration (`b_1 = 0`, `b_2^- = 0`, realized by `#^k ℂP^2`) with
   `D < M` (in particular `D < 0`).
-/

namespace OMA.S_mo_313094

/-- Euler characteristic of a closed connected oriented `4`-manifold with Poincaré duality
(`b_0 = b_4 = 1`, `b_1 = b_3`, `b_2 = b_2^+ + b_2^-`). -/
def eulerChar (b₁ b₂pos b₂neg : ℕ) : ℤ :=
  (1 : ℤ) - b₁ + (b₂pos + b₂neg) - b₁ + 1

/-- Signature `σ = b_2^+ - b_2^-` of a closed oriented `4`-manifold. -/
def signature (b₂pos b₂neg : ℕ) : ℤ :=
  (b₂pos : ℤ) - b₂neg

/-- The Atiyah-Hitchin-Singer virtual dimension `D = 4 N Q - (N^2 - 1) * ((χ + σ) / 2)`
of the `SU(N)` instanton moduli space. -/
def ahsVirtualDim (N : ℕ) (Q : ℤ) (b₁ b₂pos b₂neg : ℕ) : ℤ :=
  4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * ((eulerChar b₁ b₂pos b₂neg + signature b₂pos b₂neg) / 2)

theorem main :
    (∀ (b₁ b₂pos b₂neg : ℕ),
      eulerChar b₁ b₂pos b₂neg + signature b₂pos b₂neg = 2 * (1 - (b₁ : ℤ) + b₂pos) ∧
      2 ∣ (eulerChar b₁ b₂pos b₂neg + signature b₂pos b₂neg)) ∧
    (∀ (N : ℕ) (Q : ℤ) (b₁ b₂pos b₂neg : ℕ),
      ahsVirtualDim N Q b₁ b₂pos b₂neg =
        4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * (1 - (b₁ : ℤ) + b₂pos)) ∧
    (∀ (N : ℕ), 2 ≤ N →
      ∃ (Q : ℤ) (b₂pos : ℕ), 0 < Q ∧ ahsVirtualDim N Q 0 b₂pos 0 = 0) ∧
    (∀ (N : ℕ) (Q : ℤ) (b₁ b₂pos b₂neg : ℕ),
      ahsVirtualDim N Q b₁ b₂pos b₂neg < 0 ↔
        4 * (N : ℤ) * Q < ((N : ℤ) ^ 2 - 1) * (1 - (b₁ : ℤ) + b₂pos)) ∧
    (∀ (N : ℕ) (Q M : ℤ), 2 ≤ N →
      ∃ (b₂pos : ℕ), ahsVirtualDim N Q 0 b₂pos 0 < M) := by
  sorry

end OMA.S_mo_313094
