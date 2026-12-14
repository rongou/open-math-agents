import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Question on Atiyah–Patodi–Singer on `T³`

Source: https://mathoverflow.net/questions/187807
Credit: @yhay81

In the computation of the Atiyah–Patodi–Singer `ξ`-invariant
`ξ_α = (h_α + η_α(0)) / 2` for the standard Dirac operator `D_α` on `T³` twisted by a flat
line bundle `L_α` with holonomies `α = (α₁, α₂, α₃) ∈ {±1}³`, the eigenvalues of `D_α` are
`± √(n₁² + n₂² + n₃²)` with `n_i ∈ ℤ` when `α_i = +1` and `n_i ∈ ℤ + 1/2` when `α_i = -1`.

We verify the zero-mode count and spectral gap underlying `ξ_α`:
1. If `α_i = -1` (`false`) for at least one `i : Fin 3`, then every mode has
   `n₁² + n₂² + n₃² ≥ 1 / 4 > 0`, so there are no zero modes (`h_α = 0`, `ξ_α = 0`).
2. If `α = (+1, +1, +1)` (`∀ i, α i = true`), then `n₁² + n₂² + n₃² = 0` if and only if
   `k = (0, 0, 0)` (unique zero momentum mode, giving 2 spinor zero modes `h_α = 2` and
   `ξ_α = 1`).
3. Equivalently, there exists `k : Fin 3 → ℤ` with `∑ i, (k i + shift(α i))² = 0` if and only
   if `∀ i, α i = true`.
-/

namespace OMA.S_mo_187807

noncomputable def shiftedMom (α : Fin 3 → Bool) (k : Fin 3 → ℤ) (i : Fin 3) : ℝ :=
  (k i : ℝ) + if α i then 0 else (1 / 2 : ℝ)

noncomputable def diracEigSq (α : Fin 3 → Bool) (k : Fin 3 → ℤ) : ℝ :=
  ∑ i : Fin 3, (shiftedMom α k i) ^ 2

theorem main :
    (∀ (α : Fin 3 → Bool) (k : Fin 3 → ℤ),
      (∃ i : Fin 3, α i = false) → (1 / 4 : ℝ) ≤ diracEigSq α k) ∧
    (∀ k : Fin 3 → ℤ,
      diracEigSq (fun _ => true) k = 0 ↔ k = 0) ∧
    (∀ α : Fin 3 → Bool,
      (∃ k : Fin 3 → ℤ, diracEigSq α k = 0) ↔ ∀ i : Fin 3, α i = true) := by
  sorry

end OMA.S_mo_187807
