import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Ordered series for the Dirichlet eta function

Source: https://mathoverflow.net/questions/142629 (Agno).
Credit: @neoKMS0

The displayed difference in the question uses ordinary partial sums.
The first summand below is reindexed so its initial term has index zero.
The eta function takes its removable value at argument one.
-/

namespace OMA.S_mo_142629

open Filter
open scoped BigOperators Topology

noncomputable def leftTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s + (-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n : ℂ) + 1))) / ((n : ℂ) + 1) ^ s

noncomputable def rightTerm (s : ℂ) (n : ℕ) : ℂ :=
  (s + (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ))) / ((n : ℂ) + 1) ^ s

open Classical in
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  if s = 1 then (Real.log 2 : ℂ) else (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s

theorem main :
    ∀ s : ℂ, 1 < s.re →
      ∃ leftSum rightSum : ℂ,
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, leftTerm s n) atTop (𝓝 leftSum) ∧
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, rightTerm s n) atTop (𝓝 rightSum) ∧
        (leftSum - rightSum) / (2 * (s - 1)) = (2 / (1 - s)) * dirichletEta (s - 1) ∧
        (Summable (fun n ↦ ‖leftTerm s n‖) ↔ 2 < s.re) ∧
        (Summable (fun n ↦ ‖rightTerm s n‖) ↔ 2 < s.re) := by
  sorry

end OMA.S_mo_142629
