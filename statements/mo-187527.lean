import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Littlewood-Paley dyadic partition of unity
Source: https://mathoverflow.net/questions/187527 (question body, opening construction)

The question recalls the Littlewood-Paley dyadic decomposition on `ℝ^n`:
given `φ` with `φ(ξ) = 1` for `‖ξ‖ ≤ 1` and `φ(ξ) = 0` for `‖ξ‖ ≥ 2`, one sets
`φ_0 = φ` and `φ_{j+1}(ξ) = φ(2^{-(j+1)} ξ) - φ(2^{-j} ξ)`, obtaining dyadic
annular support `2^j ≤ ‖ξ‖ ≤ 2^{j+2}` and the resolution of unity
`∑_{k=0}^∞ φ_k(ξ) = 1`.

We formalize this for any real normed space `E` (in particular `ℝ^n`):
1. For every `j : ℕ` and `ξ : E`, if `‖ξ‖ ≤ 2^j` or `2^(j+2) ≤ ‖ξ‖`, then `φ_{j+1}(ξ) = 0`.
2. For every `N : ℕ` and `ξ : E`, `∑ k ∈ Finset.range (N + 1), φ_k ξ = φ ((2 : ℝ)^(-N : ℤ) • ξ)`.
3. For every `ξ : E`, `HasSum (fun k => φ_k ξ) 1` and `∑' k : ℕ, φ_k ξ = 1`.

Credit: @yhay81

Not stated: smoothness of `φ`, tempered distributions, Paley-Wiener-Schwartz,
or equivalence of Besov space norms.
-/
namespace OMA.S_mo_187527

noncomputable def dyadicPiece {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) : ℕ → E → ℝ
  | 0, ξ => φ ξ
  | j + 1, ξ => φ (((2 : ℝ) ^ (-(j + 1 : ℤ))) • ξ) - φ (((2 : ℝ) ^ (-(j : ℤ))) • ξ)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℝ),
      (∀ ξ : E, ‖ξ‖ ≤ 1 → φ ξ = 1) →
      (∀ ξ : E, 2 ≤ ‖ξ‖ → φ ξ = 0) →
      (∀ (j : ℕ) (ξ : E), (‖ξ‖ ≤ (2 : ℝ) ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖ξ‖) →
        dyadicPiece φ (j + 1) ξ = 0) ∧
      (∀ (N : ℕ) (ξ : E),
        ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ =
          φ (((2 : ℝ) ^ (-(N : ℤ))) • ξ)) ∧
      (∀ (ξ : E), HasSum (fun k => dyadicPiece φ k ξ) 1 ∧
        ∑' k : ℕ, dyadicPiece φ k ξ = 1) := by
  sorry

end OMA.S_mo_187527
