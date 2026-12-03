import Mathlib

/-!
# The Burau matrix of a full twist

Source: https://arxiv.org/abs/2403.03754, Proposition `thm:twist_rep` (Joe Boninger, "Twisted
knots and the perturbed Alexander invariant").

The unreduced Burau representation `ψ : B_n → GL_n(ℤ[T, T⁻¹])` sends the generator `σ_k`
(`k = 1, …, n - 1`) to the matrix that is the identity except for the `2 × 2` block in rows and
columns `k, k + 1`, which is `[[1 - T, T], [1, 0]]`. The full twist is
`Ω_n = (σ₁ σ₂ ⋯ σ_{n-1})ⁿ`. The proposition (for `n ≥ 2`):
`ψ(Ω_n)_{ij} = T^{j-1} (1 - T)` for `i ≠ j`, and
`ψ(Ω_n)_{ii} = 1 - (1 - T) ∑_{m = 1, m ≠ i}^{n} T^{m-1}`.

Conventions: only nonnegative powers of `T` occur, so matrices have entries in `ℤ[X]` with
`X = T`; indices are `0`-based (`Fin n`), so the paper's `T^{j-1}` is `X ^ j` and the block of
`σ_k` sits in rows and columns `k - 1, k`. `sigma n k` is `ψ(σ_k)` and `fullTwist n` is
`ψ(Ω_n) = (ψ(σ₁) ψ(σ₂) ⋯ ψ(σ_{n-1}))ⁿ`.

Credit: @yhay81

Not stated: the paper's results on powers of full twists, the perturbed Alexander invariant
`ρ₁` and twisted knots.
-/

namespace OMA.S_arxiv_2403_03754

open Polynomial

/-- `ψ(σ_k)`: the identity except for the block `[[1 - X, X], [1, 0]]` in rows and columns
`k - 1, k` (0-based). -/
noncomputable def sigma (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] := fun i j =>
  if (i : ℕ) + 1 = k ∧ (j : ℕ) + 1 = k then 1 - X
  else if (i : ℕ) + 1 = k ∧ (j : ℕ) = k then X
  else if (i : ℕ) = k ∧ (j : ℕ) + 1 = k then 1
  else if (i : ℕ) = k ∧ (j : ℕ) = k then 0
  else if (i : ℕ) = (j : ℕ) then 1 else 0

/-- `ψ(Ω_n) = (ψ(σ₁) ψ(σ₂) ⋯ ψ(σ_{n-1}))ⁿ`. -/
noncomputable def fullTwist (n : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  ((List.range (n - 1)).map (fun k => sigma n (k + 1))).prod ^ n

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ i j : Fin n,
    fullTwist n i j =
      if i = j then 1 - (1 - X) * ∑ m ∈ Finset.univ.erase i, (X : ℤ[X]) ^ (m : ℕ)
      else X ^ (j : ℕ) * (1 - X) := by
  sorry

end OMA.S_arxiv_2403_03754
