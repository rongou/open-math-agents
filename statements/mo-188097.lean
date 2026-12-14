import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Simultaneous eigenvectors under the full set of weighted Laplacians on a `g`-fold product of the Poincaré half-plane

Source: https://mathoverflow.net/questions/188097
Credit: @yhay81

On a `g`-fold product `ℍ^g` of the Poincaré upper half-plane, the weight-`w_j` Laplacian
`Δ_j[w_j] = -y_j² (∂_{x_j}² + ∂_{y_j}²) + i w_j y_j ∂_{x_j}` reduces on functions depending only
on `y = (y₁, ..., y_g) ∈ (0, ∞)^g` to `-y_j² ∂_{y_j}²`. For parameters `μ_j = s_j - w_j / 2 ≠ 1/2`,
each factor has the two power solutions `y_j^{μ_j}` and `y_j^{1 - μ_j}` with eigenvalue
`μ_j (1 - μ_j)`.

We formalize the `2^g`-dimensional family of simultaneous eigenfunctions
`Φ_b(y) = ∏_j y_j^{e_j(b_j)}` (`b : Fin g → Bool`, `e_j(true) = μ_j`, `e_j(false) = 1 - μ_j`):
1. Every `Φ_b` is a simultaneous eigenfunction of `-y_j² ∂_{y_j}²` with eigenvalue `μ_j (1 - μ_j)`
   for all `j : Fin g` and all `y ∈ (0, ∞)^g`.
2. The `2^g` functions `Φ_b` are linearly independent over `ℝ` on `(0, ∞)^g`.
-/

namespace OMA.S_mo_188097

noncomputable def eigenExp {g : ℕ} (s : Fin g → ℝ) (w : Fin g → ℤ)
    (b : Fin g → Bool) (j : Fin g) : ℝ :=
  if b j then s j - (w j : ℝ) / 2 else 1 - (s j - (w j : ℝ) / 2)

noncomputable def eigenFn {g : ℕ} (s : Fin g → ℝ) (w : Fin g → ℤ)
    (b : Fin g → Bool) (y : Fin g → ℝ) : ℝ :=
  ∏ j : Fin g, (y j) ^ (eigenExp s w b j)

theorem main :
    ∀ (g : ℕ) (s : Fin g → ℝ) (w : Fin g → ℤ),
      (∀ j : Fin g, s j - (w j : ℝ) / 2 ≠ 1 / 2) →
      (∀ (b : Fin g → Bool) (j : Fin g) (y : Fin g → ℝ),
        (∀ i : Fin g, 0 < y i) →
        -(y j) ^ 2 *
            deriv (fun t => deriv (fun u => eigenFn s w b (Function.update y j u)) t) (y j) =
          (s j - (w j : ℝ) / 2) * (1 - (s j - (w j : ℝ) / 2)) * eigenFn s w b y) ∧
      (∀ c : (Fin g → Bool) → ℝ,
        (∀ y : Fin g → ℝ, (∀ i : Fin g, 0 < y i) →
          ∑ b : Fin g → Bool, c b * eigenFn s w b y = 0) →
        ∀ b : Fin g → Bool, c b = 0) := by
  sorry

end OMA.S_mo_188097
