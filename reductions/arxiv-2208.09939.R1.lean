import OMAStatements.S_arxiv_2208_09939

/-!
# Reduction R1 of arxiv-2208.09939 (Sadykov–Trunov cylindrical-ball conjecture)

Credit: @bigdegenenergy

We split the conjecture by the ambient dimension `n`.

* H1 (provable now, classical): dimensions `n ≤ 1`.
  For `n = 0` the space is a point: take `H = univ` with any `ε > 0`. Both faces are
  empty, and corners and flow-saturation hold trivially.
  For `n = 1`, `f'` is continuous and nonzero on each punctured side of `x₀`, so by
  the IVT it has constant sign on each side. Take `H = [x₀ - a, x₀ + b]` inside `U`,
  with the endpoints on the levels `f x₀ ± ε` (a monotone point) or both on one level
  (a local extremum). Use `g = 1` and `X = f'`. The charts `y ↦ ±(y - p)` give the
  corners and faces. A continuous flow segment that leaves `H` must cross an endpoint,
  where `f` leaves `[f x₀ - ε, f x₀ + ε]`, so it leaves the slab. That gives
  flow-saturation.
* H2 (open remainder): dimensions `n ≥ 2`, which is the actual conjecture.

Combination: case split on `n ≤ 1` versus `2 ≤ n`.
-/

namespace OMA.R_arxiv_2208_09939_R1

open OMA.S_arxiv_2208_09939
open scoped ContDiff

/-- Low-dimensional case `n ≤ 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 1 → ∀ (U : Set (Coordinates n)) (f : Coordinates n → ℝ)
      (x₀ : Coordinates n),
      IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
      (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
      ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

/-- The open remainder: dimensions `n ≥ 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (U : Set (Coordinates n)) (f : Coordinates n → ℝ)
      (x₀ : Coordinates n),
      IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
      (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
      ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_09939.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 1
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_arxiv_2208_09939_R1
