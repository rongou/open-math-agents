import Mathlib
/-! # Is there an analogue of distributions in characteristic p?
Source: https://mathoverflow.net/questions/141938

Point-supported algebraic distributions on the affine line are linear functionals
factoring through some infinitesimal truncation. They are generated from point
evaluation by the transposed Hasse differential operators. Ordinary differentiation
alone breaks down at order p. The transpose action has the divided-power law.
-/
namespace OMA.S_mo_141938
open Polynomial
abbrev Dual (K : Type*) [Field K] := K[X] →ₗ[K] K
noncomputable def delta (K : Type*) [Field K] (i : ℕ) : Dual K := lcoeff K i

theorem main : ∀ (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p],
    (∀ (N : ℕ) (u : Dual K),
      (∀ f : K[X], X^(N+1) ∣ f → u f = 0) ↔
        ∃ a : ℕ → K, u = ∑ i ∈ Finset.range (N+1), a i • ((delta K 0).comp (hasseDeriv i))) ∧
    (∀ i j : ℕ, (delta K i).comp (hasseDeriv j) =
      ((i+j).choose j : K) • delta K (i+j)) ∧
    ((delta K (p-1)).comp derivative = 0 ∧
      (delta K 0).comp (hasseDeriv p) = delta K p ∧ delta K p ≠ 0) := by sorry
end OMA.S_mo_141938
