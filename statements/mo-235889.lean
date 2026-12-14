import Mathlib
/-! # Divergence theorem on stratified spaces
https://mathoverflow.net/questions/235889

Counterexample in dimension one. The finite frontier is a closed discrete
0-submanifold (the sole stratum); its surface integral is a counting sum.
Even allowing arbitrary unit normals, the flux identity fails.
-/
namespace OMA.S_mo_235889
open Set MeasureTheory
 theorem main : ∃ (U : Set ℝ) (S : Finset ℝ) (F : ℝ → ℝ),
    IsOpen U ∧ Bornology.IsBounded U ∧ frontier U = (S : Set ℝ) ∧
    DiscreteTopology (S : Set ℝ) ∧ closure (S : Set ℝ) = S ∧
    ContDiff ℝ ⊤ F ∧ ∀ ν : ℝ → ℝ, (∀ x ∈ S, |ν x| = 1) →
    (∫ x in U, deriv F x) ≠ ∑ x ∈ S, F x * ν x := by sorry
end OMA.S_mo_235889
