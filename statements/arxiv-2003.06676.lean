import Mathlib

/-!
# Commutator bounds for positive operators

Source: https://arxiv.org/abs/2003.06676, Lemma (label `lem:pos-comm-bd`) (Kevin D. Stubbs,
Alexander B. Watson and Jianfeng Lu, "Existence and computation of generalized Wannier functions
for non-periodic systems in two dimensions and higher")

Let `B, C` be two bounded operators. If `B` is positive semidefinite then
`‖[B, C]‖ ≤ ‖B‖ ‖C‖`. If both `B` and `C` are positive semidefinite then
`‖[B, C]‖ ≤ (1/2) ‖B‖ ‖C‖`.

Conventions: the operators act on a complex Hilbert space `H` (`H →L[ℂ] H`, with the operator
norm), `[B, C] = B C - C B`, and "positive semidefinite" is `0 ≤ B` in the usual order on
operators (`B` self-adjoint with `⟪B x, x⟫ ≥ 0`).

Credit: @yhay81

Not stated: the paper's results on generalized Wannier functions.
-/

namespace OMA.S_arxiv_2003_06676

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B C : H →L[ℂ] H), 0 ≤ B →
    ‖B * C - C * B‖ ≤ ‖B‖ * ‖C‖ ∧ (0 ≤ C → ‖B * C - C * B‖ ≤ ‖B‖ * ‖C‖ / 2) := by
  sorry

end OMA.S_arxiv_2003_06676
