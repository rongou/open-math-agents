import Mathlib
/-! # Control on the locus of bad reduction for divisors
https://mathoverflow.net/questions/427266

On the fixed projective line over ℤ, a monic integral polynomial irreducible over ℚ cuts out a horizontal prime divisor (its homogenization misses infinity). The components in each fiber are indexed by distinct monic irreducible factors. Infinitely many fibers with two different factors already force unbounded partial sums. -/
namespace OMA.S_mo_427266
open Polynomial
 def Component (F : ℤ[X]) (p : ℕ) (g : (ZMod p)[X]) : Prop :=
  g.Monic ∧ Irreducible g ∧ g ∣ F.map (Int.castRingHom (ZMod p))
theorem main : (∃ F : ℤ[X], F.Monic ∧ Irreducible (F.map (Int.castRingHom ℚ)) ∧
    ∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ ∃ g h : (ZMod p)[X], Component F p g ∧ Component F p h ∧ g ≠ h) ∧
    (∃ F : ℤ[X], F.Monic ∧ Irreducible (F.map (Int.castRingHom ℚ)) ∧
      ∀ p : ℕ, Nat.Prime p → ∃! g, Component F p g) := by sorry
end OMA.S_mo_427266
