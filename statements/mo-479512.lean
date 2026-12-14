import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Sign

/-!
# Incidence coefficients in homological integration theory

Source: https://mathoverflow.net/questions/479512
Credit: @yhay81

The question asks for an analogue of the CW-complex incidence coefficient `[σ, τ]`
for currents with mass norm `‖·‖`. The accepted answer proposes the formula
`[σ, τ] = sign(‖∂σ + τ‖ - ‖∂σ - τ‖)`.

We formalize the `ℓ¹` mass norm `massNorm f = ∑ i, |f i|` on formal chains
`f : ι → ℝ` (for finite cell index type `ι`) and prove that for every chain `∂σ : ι → ℝ`
and every unit-mass basis cell `τ = Pi.single j 1` (`j : ι`):
1. If `∂σ j ∈ [-1, 1]` (in particular for cellular incidence coefficients `∂σ j ∈ {-1, 0, 1}`),
   then `massNorm (∂σ + τ) - massNorm (∂σ - τ) = 2 * ∂σ j`;
2. Consequently, `Real.sign (massNorm (∂σ + τ) - massNorm (∂σ - τ)) = Real.sign (∂σ j)`,
   recovering the exact incidence coefficient `∂σ j ∈ {-1, 0, 1}` (and giving `0` whenever
   `∂σ j = 0`, i.e. when `τ` does not appear in `∂σ`).
-/

namespace OMA.S_mo_479512

/-- The `ℓ¹` mass norm `∑ i, |f i|` on formal chains over a finite set of unit-mass cells `ι`. -/
def massNorm {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ :=
  ∑ i : ι, |f i|

theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (bdy : ι → ℝ) (j : ι),
      -1 ≤ bdy j → bdy j ≤ 1 →
      let τ : ι → ℝ := Pi.single j 1
      massNorm (bdy + τ) - massNorm (bdy - τ) = 2 * bdy j ∧
      Real.sign (massNorm (bdy + τ) - massNorm (bdy - τ)) = Real.sign (bdy j) := by
  sorry

end OMA.S_mo_479512
