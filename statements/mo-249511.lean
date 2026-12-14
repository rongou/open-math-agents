import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

/-!
# Dirac operator for tensor product of spinors

Source: https://mathoverflow.net/questions/249511
Credit: @yhay81

The question considers the twisted Dirac operator `D = ∑_i (e_i ⊗ 1) ∇_{e_i}` on the
tensor product `Σ ⊗ Σ` of spinor bundles (with `∇ = ∇_1 ⊗ 1 + 1 ⊗ ∇_2`) and asks whether
the Lichnerowicz formula
`D^2 = Δ ⊗ 1 + 1 ⊗ Δ + 2 ∑_i (∇_{e_i} ⊗ ∇_{e_i}) + r / 4`
and the resulting eigenvalue lower bound `λ ≥ r / 4` hold.

The answer is **no**: expanding `D^2` gives the twisted Weitzenböck–Lichnerowicz formula
`D^2 = Δ_1 + Δ_2 - 2 ∑_i ∇_{1,i} ∇_{2,i} + (1/2) ∑_{i,j} c_i c_j R_1(i,j) + (1/2) ∑_{i,j} c_i c_j R_2(i,j)`,
where `Δ_k = -∑_i ∇_{k,i}^2`. The proposed formula has the opposite sign on the cross term
and omits the twisting curvature endomorphism `K_twist = (1/2) ∑_{i,j} c_i c_j R_2(i,j)`.

We formalize both:
1. **Exact twisted Weitzenböck–Lichnerowicz identity:** In any `ℝ`-algebra `A` with
   Clifford generators `c : Fin n → A` (`c i * c j + c j * c i = -2 δ_{ij}`) and commuting
   factor connections `∇₁, ∇₂ : Fin n → A` (commuting with `c` at the center of a normal
   frame and with each other), `D = ∑_i c_i (∇₁_i + ∇₂_i)` satisfies
   `D^2 = (-∑_i ∇₁_i^2) + (-∑_i ∇₂_i^2) - 2 ∑_i ∇₁_i ∇₂_i + (1/2) ∑_{i,j} c_i c_j [∇₁_i, ∇₁_j] + (1/2) ∑_{i,j} c_i c_j [∇₂_i, ∇₂_j]`.
2. **Counterexample on `S^2` (`n = 2`, scalar curvature `r = 2`):** On `S^2`, the spinor
   curvature satisfies `R^Σ(e_0, e_1) = -(1/2) c_0 c_1`, so the Lichnerowicz term gives
   `+(1/2) = r / 4`, while the omitted twisting curvature term `(c_0 c_1) ⊗ R^Σ(e_0, e_1)`
   has eigenvalues `± 1/2`. In particular, the eigenvalue `-1/2` cancels `r / 4 = 1/2` to
   give `0`, refuting both OP's formula and the lower bound `D^2 ≥ r / 4`.
-/

namespace OMA.S_mo_249511

/-- Commutator `[x, y] = x * y - y * x` in a ring. -/
def comm {A : Type*} [Ring A] (x y : A) : A :=
  x * y - y * x

theorem main :
    (∀ (A : Type) [Ring A] [Algebra ℝ A] (n : ℕ)
      (c nabla1 nabla2 : Fin n → A),
      (∀ i : Fin n, c i * c i = -1) →
      (∀ i j : Fin n, i ≠ j → c i * c j = -(c j * c i)) →
      (∀ i j : Fin n, c i * nabla1 j = nabla1 j * c i) →
      (∀ i j : Fin n, c i * nabla2 j = nabla2 j * c i) →
      (∀ i j : Fin n, nabla1 i * nabla2 j = nabla2 j * nabla1 i) →
      let D : A := ∑ i : Fin n, c i * (nabla1 i + nabla2 i)
      D * D =
        (-(∑ i : Fin n, nabla1 i * nabla1 i)) +
        (-(∑ i : Fin n, nabla2 i * nabla2 i)) -
        (2 : ℝ) • (∑ i : Fin n, nabla1 i * nabla2 i) +
        (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla1 i) (nabla1 j)) +
        (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla2 i) (nabla2 j))) ∧
    (∀ (s₁ s₂ : ℝ), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      let r : ℝ := 2
      let ω₁ : ℂ := (s₁ : ℂ) * Complex.I
      let R₂ : ℂ := -(1 / 2 : ℂ) * ((s₂ : ℂ) * Complex.I)
      let lichTerm : ℂ := -(1 / 2 : ℂ) * (ω₁ * ω₁)
      let twistTerm : ℂ := ω₁ * R₂
      lichTerm = (r / 4 : ℂ) ∧
      twistTerm = ((s₁ * s₂) / 2 : ℂ) ∧
      (s₁ = 1 ∧ s₂ = -1 → twistTerm ≠ 0 ∧ lichTerm + twistTerm = 0)) := by
  sorry

end OMA.S_mo_249511
