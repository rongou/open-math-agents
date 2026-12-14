import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Complex.Basic

/-!
# Extension of a bounded operator on manifold

Source: https://mathoverflow.net/questions/169153
Credit: @yhay81

The question asks how to extend an operator `A` (such as a pseudodifferential operator in
`L^0_{ρ,δ}(M)` on a compact manifold `M`) from a dense smooth subspace `C_0^∞(M)` to a
bounded operator on `L^2(M)` using a finite partition of unity `{φ_i}`, noting that
considering only singly-localized pieces `φ_j A` fails because `supp(Au)` may be disjoint
from `supp(u)`.

The resolution is the bilinear (doubly-localized) partition-of-unity decomposition
`A = ∑_{i, j} M_i A M_j`, where `M_i` denotes multiplication by `φ_i`. We formalize this
operator-extension theorem for any complete complex normed space `E` (such as `L^2(M)`)
and dense subspace `D` (such as `C_0^∞(M)`):
1. **Bilinear partition-of-unity identity:** If `∑ i, M_D i u = u` on `D` and
   `∑ i, M_E i x = x` on `E`, then `A u = ∑ i, ∑ j, M_E i (A (M_D j u))` for every `u ∈ D`.
2. **Global norm bound:** If each doubly-localized piece satisfies
   `‖M_E i (A (M_D j u))‖ ≤ C i j * ‖(u : E)‖` on `D`, then
   `‖A u‖ ≤ (∑ i, ∑ j, C i j) * ‖(u : E)‖` for every `u ∈ D`.
3. **Unique continuous extension to `E`:** There exists a unique continuous linear
   operator `Ā : E →L[ℂ] E` such that `Ā u = A u` for all `u ∈ D`, and `Ā` satisfies the
   same global bound `‖Ā x‖ ≤ (∑ i, ∑ j, C i j) * ‖x‖` for all `x ∈ E`.
-/

namespace OMA.S_mo_169153

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (D : Submodule ℂ E) (k : ℕ)
      (M_D : Fin k → (D →ₗ[ℂ] D))
      (M_E : Fin k → (E →ₗ[ℂ] E))
      (A : D →ₗ[ℂ] E)
      (C : Fin k → Fin k → ℝ),
      Dense (D : Set E) →
      (∀ u : D, ∑ i : Fin k, M_D i u = u) →
      (∀ x : E, ∑ i : Fin k, M_E i x = x) →
      (∀ i j : Fin k, ∀ u : D, ‖M_E i (A (M_D j u))‖ ≤ C i j * ‖(u : E)‖) →
      (∀ u : D, A u = ∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u))) ∧
      (∀ u : D, ‖A u‖ ≤ (∑ i : Fin k, ∑ j : Fin k, C i j) * ‖(u : E)‖) ∧
      ∃! Abar : E →L[ℂ] E,
        (∀ u : D, Abar u = A u) ∧
        (∀ x : E, ‖Abar x‖ ≤ (∑ i : Fin k, ∑ j : Fin k, C i j) * ‖x‖) := by
  sorry

end OMA.S_mo_169153
