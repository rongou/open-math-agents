import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Making a space UMD via interpolation

Source: https://mathoverflow.net/questions/436256 (question body).
Credit: @yhay81

The question recalls the UMD-`p` (Unconditional Martingale Difference) inequality for a
Banach space `B`:
`(E ‖∑ ε_i d_i‖^p)^(1/p) ≤ C_p (E ‖∑ d_i‖^p)^(1/p)`
for martingale difference sequences `(d_i)` and signs `ε_i ∈ {-1, 1}`.

We state the baseline Hilbert-space case `p = 2` with optimal UMD-2 constant `C₂ = 1`:
1. Pointwise orthogonality: for any pairwise orthogonal finite family `d : Fin n → H` in a
   real inner product space `H` and any signs `ε : Fin n → ℝ` with `(ε i)^2 = 1`,
   `‖∑ i, ε i • d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2` and `‖∑ i, ε i • d i‖ ^ 2 = ‖∑ i, d i‖ ^ 2`.
2. Weighted `L²` (finite-probability martingale difference) form: for any weights
   `p : Fin m → ℝ` and `d : Fin n → Fin m → H` satisfying `L²`-orthogonality
   `∀ i ≠ j, ∑ ω, p ω * ⟪d i ω, d j ω⟫ = 0`, we have
   `∑ ω, p ω * ‖∑ i, ε i • d i ω‖ ^ 2 = ∑ ω, p ω * ‖∑ i, d i ω‖ ^ 2`.

Not stated here: how the UMD constant of general Banach spaces behaves under complex or real
interpolation.
-/

namespace OMA.S_mo_436256

open scoped RealInnerProductSpace

/-- Real inner product spaces satisfy the UMD-2 identity with constant `C₂ = 1`, both for
pairwise orthogonal vectors and for `L²`-orthogonal finite-probability families. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (n : ℕ) (ε : Fin n → ℝ), (∀ i, (ε i) ^ 2 = 1) →
      (∀ d : Fin n → H, (∀ i j, i ≠ j → ⟪d i, d j⟫ = 0) →
        ‖∑ i, ε i • d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 ∧
        ‖∑ i, ε i • d i‖ ^ 2 = ‖∑ i, d i‖ ^ 2) ∧
      (∀ (m : ℕ) (p : Fin m → ℝ) (d : Fin n → Fin m → H),
        (∀ i j, i ≠ j → ∑ ω, p ω * ⟪d i ω, d j ω⟫ = 0) →
        ∑ ω, p ω * ‖∑ i, ε i • d i ω‖ ^ 2 = ∑ ω, p ω * ‖∑ i, d i ω‖ ^ 2) := by
  sorry

end OMA.S_mo_436256
