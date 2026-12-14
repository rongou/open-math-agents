import Mathlib

/-!
# A weighted divergence form for `Δ + γ ∑ xᵢxⱼ/|x|² ∂ᵢ∂ⱼ`

Source: https://mathoverflow.net/questions/420024 (Liouville theorem for linear equation),
a comment on the question by Giorgio Metafune: the operator
`L φ = Δφ + γ ∑_{i,j} (xᵢ xⱼ / |x|²) φ_{xᵢxⱼ}` on `ℝᴺ ∖ {0}` is symmetric with respect to the
measure `|x|^r dx` with `r = (N - 1)/(γ + 1) - N + 1`. (The asker replied that this gave what
was needed; the question has no answer.)

Symmetry of `L` for the weight `w = |x|^r` is the statement that `w L` is in divergence form:
`|x|^r L φ = ∑ⱼ ∂ⱼ ( |x|^r ∑ᵢ Aᵢⱼ(x) ∂ᵢ φ )` with the symmetric matrix
`Aᵢⱼ(x) = δᵢⱼ + γ xᵢ xⱼ / |x|²`; integrating against a test function `ψ` and integrating by
parts then gives `∫ ψ (L φ) |x|^r dx = -∫ |x|^r ⟨A ∇φ, ∇ψ⟩ dx`, which is symmetric in `φ, ψ`.
This file states that pointwise identity.

Conventions: `ℝᴺ` is `EuclideanSpace ℝ (Fin N)` with its Euclidean norm `|x| = ‖x‖`;
`pd i g y` is the partial derivative `∂g/∂xᵢ (y)`, the Fréchet derivative applied to the
`i`-th unit vector, and `pd i (pd j φ)` is `φ_{xⱼxᵢ}`; `|x|^r` is `Real.rpow`. The identity is
stated at any point `x ≠ 0` near which `φ` is `C²` (`ContDiffAt ℝ 2 φ x`), for every real
`γ ≠ -1` (for `γ = -1` the exponent `r` is undefined).

Credit: @yhay81

Not stated: the integrated symmetry `∫ ψ (Lφ) |x|^r = ∫ φ (Lψ) |x|^r` for test functions,
and anything about the Liouville theorems the question asks for.
-/

namespace OMA.S_mo_420024

/-- The partial derivative `∂g/∂xᵢ` at `y` on `ℝᴺ = EuclideanSpace ℝ (Fin N)`. -/
noncomputable def pd {N : ℕ} (i : Fin N) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ g y (EuclideanSpace.single i 1)

theorem main : ∀ (N : ℕ) (γ : ℝ), γ ≠ -1 → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)), x ≠ 0 → ContDiffAt ℝ 2 φ x →
    ‖x‖ ^ ((N - 1 : ℝ) / (γ + 1) - N + 1) *
        (∑ i, pd i (pd i φ) x + γ * ∑ i, ∑ j, x i * x j / ‖x‖ ^ 2 * pd i (pd j φ) x) =
      ∑ j, pd j (fun y => ‖y‖ ^ ((N - 1 : ℝ) / (γ + 1) - N + 1) *
        ∑ i, ((if i = j then 1 else 0) + γ * (y i * y j / ‖y‖ ^ 2)) * pd i φ y) x := by
  sorry

end OMA.S_mo_420024
