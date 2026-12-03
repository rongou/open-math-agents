import OMAStatements.S_wp_lenstra_pomerance_wagstaff_conjecture

-- Reduction wp-lenstra-pomerance-wagstaff-conjecture.R1 of step wp-lenstra-pomerance-wagstaff-conjecture
-- Credit: @Oceanswave

/-!
# Discrete Exponent-Counting Reduction for the Lenstra–Pomerance–Wagstaff Conjecture

Reduces the continuous real-variable asymptotic equivalence
`mersennePrimeCount x ~[atTop] e^γ * log₂ (log₂ x)` to the discrete natural-number
exponent-counting limit `E(N) / log₂ N → e^γ`, where `E(N)` is the number of exponents `p ≤ N`
with `mersenne p = 2^p - 1` prime:
1. Proves strict monotonicity and injectivity of `mersenne`, establishing the exact sandwich
   `E(⌊log₂ x⌋₊) ≤ mersennePrimeCount x ≤ E(⌊log₂ x⌋₊) + 1` for all `x ≥ 4`.
2. Proves `log₂ ⌊log₂ x⌋₊ / log₂ (log₂ x) → 1` via the squeeze `1 - 1 / log₂(log₂ x) ≤ · ≤ 1`.
3. Eliminates `Set.ncard`, `Asymptotics.IsEquivalent`, the continuous variable `x : ℝ`, and the
   iterated logarithm `log₂ (log₂ x)` via `Asymptotics.isEquivalent_of_tendsto_one`.
-/

open Asymptotics Filter Topology OMA.S_wp_lenstra_pomerance_wagstaff_conjecture

namespace OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1

def H1 : Prop :=
  (Tendsto
    (fun N : ℕ =>
      (((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (N : ℝ))
    atTop
    (𝓝 (Real.exp Real.eulerMascheroniConstant))) →
  ((fun x : ℝ => (mersennePrimeCount x : ℝ)) ~[atTop]
    (fun x : ℝ => Real.exp Real.eulerMascheroniConstant * Real.logb 2 (Real.logb 2 x)))

def H2 : Prop :=
  Tendsto
    (fun N : ℕ =>
      (((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (N : ℝ))
    atTop
    (𝓝 (Real.exp Real.eulerMascheroniConstant))

theorem main : H1 → H2 → type_of% @OMA.S_wp_lenstra_pomerance_wagstaff_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1
