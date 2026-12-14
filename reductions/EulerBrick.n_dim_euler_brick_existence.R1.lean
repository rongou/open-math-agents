import FormalConjectures.Wikipedia.EulerBrick

-- Reduction EulerBrick.n_dim_euler_brick_existence.R1 of Open questions regarding the existence of Euler bricks — n dim euler brick existence
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Stereographic (n - 1)-Parameter Reduction (`EulerBrick.n_dim_euler_brick_existence`)

Reduces the `n`-dimensional `ℕ+` Euler hyper-brick problem (`n > 3`) to an `(n - 1)`-variable
rational stereographic system over `ℚ`:
- `H1` (provable denominator clearance): any positive rational vector `x : Fin n → ℚ` whose
  pairwise coordinate squares `x i ^ 2 + x j ^ 2` are squares in `ℚ` yields an `n`-dimensional
  `ℕ+` Euler hyper-brick.
- `H2` (provable stereographic extension): setting `x i = (t i ^ 2 - 1) / (2 * t i)` for
  `i : Fin (m + 3)` with `1 < t i` and adjoining `1` at the last coordinate produces a positive
  rational vector `x : Fin (m + 4) → ℚ` whose coordinates automatically satisfy `x i ^ 2 + 1 = □`.
- `H3` (equivalent open core): for every `m : ℕ`, there exist `t : Fin (m + 3) → ℚ` with
  `1 < t i` such that `((t i ^ 2 - 1) / (2 * t i)) ^ 2 + ((t j ^ 2 - 1) / (2 * t j)) ^ 2` is a
  rational square for all `i ≠ j`.
-/

namespace OMA.R_EulerBrick_n_dim_euler_brick_existence_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n →
    ∀ x : Fin n → ℚ, (∀ i, 0 < x i) →
      Pairwise (fun i j => IsSquare (x i ^ 2 + x j ^ 2)) →
      ∃ sides : Fin n → ℕ+, EulerBrick.IsEulerHyperBrick n sides

def H2 : Prop :=
  ∀ m : ℕ, ∀ t : Fin (m + 3) → ℚ, (∀ i, 1 < t i) →
    Pairwise (fun i j =>
      IsSquare (((t i ^ 2 - 1) / (2 * t i)) ^ 2 + ((t j ^ 2 - 1) / (2 * t j)) ^ 2)) →
    ∃ x : Fin (m + 4) → ℚ, (∀ i, 0 < x i) ∧
      Pairwise (fun i j => IsSquare (x i ^ 2 + x j ^ 2))

def H3 : Prop :=
  ∀ m : ℕ, ∃ t : Fin (m + 3) → ℚ, (∀ i, 1 < t i) ∧
    Pairwise (fun i j =>
      IsSquare (((t i ^ 2 - 1) / (2 * t i)) ^ 2 + ((t j ^ 2 - 1) / (2 * t j)) ^ 2))

theorem main : H1 → H2 → H3 → type_of% @EulerBrick.n_dim_euler_brick_existence := by
  intro hrat hparam hcore n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  obtain ⟨t, ht, hp⟩ := hcore m
  obtain ⟨x, hx, hxp⟩ := hparam m t ht hp
  exact hrat (m + 4) (by omega) x hx hxp

end OMA.R_EulerBrick_n_dim_euler_brick_existence_R1
