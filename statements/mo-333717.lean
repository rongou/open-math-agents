import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Connected.Clopen

/-!
# Nontrivial non-nilpotent idempotents in `C(X, R)` for disconnected spaces

Source: https://mathoverflow.net/questions/333717 (second comment refuting the claim in
Question 3 by taking a disconnected space `X` and using a clopen piece to define a
nontrivial idempotent not in the image of the unit map).
Credit: @yhay81

For a topological space `X` that is disconnected (`¬ IsPreconnected (Set.univ : Set X)`) and
any nontrivial commutative ring `R` equipped with the discrete topology (`[CommRing R]
[Nontrivial R] [TopologicalSpace R] [DiscreteTopology R]`), we prove that there exists a
continuous map `e : C(X, R)` such that:
1. `e * e = e` (idempotent),
2. `∀ k : ℕ, 1 ≤ k → e ^ k ≠ 0` (not nilpotent), and
3. `¬ ∃ r : R, e = ContinuousMap.const X r` (not in the image of the unit map `R → C(X, R)`).

Not stated here: the classification of finite `E_∞` ring spectra and the Mathew–Naumann–Noel
nilpotence theorem.
-/

namespace OMA.S_mo_333717

theorem main :
    ∀ (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] [Nontrivial R]
      [TopologicalSpace R] [DiscreteTopology R],
      ¬ IsPreconnected (Set.univ : Set X) →
      ∃ e : C(X, R),
        e * e = e ∧
        (∀ k : ℕ, 1 ≤ k → e ^ k ≠ 0) ∧
        ¬ ∃ r : R, e = ContinuousMap.const X r := by
  sorry

end OMA.S_mo_333717
