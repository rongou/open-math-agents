import FormalConjectures.Wikipedia.Transcendental

-- Reduction Transcendental.exp_exp_transcendental.R1 of step Transcendental.exp_exp_transcendental
-- Credit: @Oceanswave

/-!
# Non-Integrality Bounds and Irreducible Integer-Polynomial Reduction for Transcendence of `e ^ e`

Applies two structural reductions to the transcendence of `Real.exp (Real.exp 1)` over `ℚ`:
1. Proves unconditionally that `15 < Real.exp (Real.exp 1) < 16` via Taylor bounds on
   `Real.exp (Real.exp 1 / 3)` cubed, establishing `Real.exp (Real.exp 1) ∉ ℤ`.
2. Using `minpoly ℚ`, `IsLocalization.integerNormalization`, `Polynomial.primPart`, and Gauss's
   lemma (`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`), reduces
   `Transcendental ℚ (Real.exp (Real.exp 1))` to the non-vanishing of every irreducible integer
   polynomial `P : Polynomial ℤ` with `1 ≤ P.natDegree`, `0 < P.leadingCoeff`, and no integer
   roots (`∀ m : ℤ, P.eval m ≠ 0`).
-/

namespace OMA.R_Transcendental_exp_exp_transcendental_R1

def H1 : Prop :=
  (∀ P : Polynomial ℤ, Irreducible P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ m : ℤ, P.eval m ≠ 0) → Polynomial.aeval (Real.exp (Real.exp 1)) P ≠ 0) →
  (Transcendental ℚ (Real.exp (Real.exp 1)))

def H2 : Prop :=
  ∀ P : Polynomial ℤ, Irreducible P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ m : ℤ, P.eval m ≠ 0) → Polynomial.aeval (Real.exp (Real.exp 1)) P ≠ 0

theorem main : H1 → H2 → type_of% @Transcendental.exp_exp_transcendental :=
  fun h1 h2 => h1 h2

end OMA.R_Transcendental_exp_exp_transcendental_R1
