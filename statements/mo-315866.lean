import Mathlib

/-!
# Linear sections of a nonsingular cubic threefold in P^4

Source: https://mathoverflow.net/questions/315866

Faithfulness note: The question asks whether, for a nonsingular threefold `X ⊂ P^4` of
degree `d` and a point `P ∈ X`, it is possible to find a plane `H ⊂ T_P(X)` (containing `P`)
such that `X ∩ H` is not a union of `d` lines. Following the posted answer, while for `d = 2`
every plane in `T_P(X)` through `P` meets `X` in a union of two lines (or a double line),
for `d = 3` the answer is yes: we exhibit a nonsingular homogeneous cubic `F` in 5 variables
over `ℂ` (whose partial derivatives vanish simultaneously only at `0`), a point `P ∈ X`,
and an injective linear parametrization `φ : ℂ^3 → ℂ^5` of a plane `H ⊂ T_P(X)` containing `P`
such that `F ∘ φ` does not factor as a product of 3 linear forms (hence `X ∩ H` is not a
union of 3 lines).
-/

namespace OMA.S_mo_315866

/-- The homogeneous cubic `F(x_0, x_1, x_2, x_3, x_4) = x_0^2 x_1 + x_1^3 + x_2^3 + x_3^3 + x_4^3`. -/
def cubicThreefold (x : Fin 5 → ℂ) : ℂ :=
  x 0 ^ 2 * x 1 + x 1 ^ 3 + x 2 ^ 3 + x 3 ^ 3 + x 4 ^ 3

/-- The gradient of `cubicThreefold` at `x`. -/
def cubicGrad (x : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![2 * x 0 * x 1, x 0 ^ 2 + 3 * x 1 ^ 2, 3 * x 2 ^ 2, 3 * x 3 ^ 2, 3 * x 4 ^ 2]

theorem main :
    (∀ x : Fin 5 → ℂ, cubicGrad x = 0 → x = 0) ∧
    ∃ (P : Fin 5 → ℂ) (φ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)),
      P ≠ 0 ∧
      cubicThreefold P = 0 ∧
      Function.Injective φ ∧
      (∃ v : Fin 3 → ℂ, φ v = P) ∧
      (∀ v : Fin 3 → ℂ, ∑ i : Fin 5, cubicGrad P i * φ v i = 0) ∧
      ¬ ∃ (L₁ L₂ L₃ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ),
        ∀ v : Fin 3 → ℂ, cubicThreefold (φ v) = L₁ v * L₂ v * L₃ v := by
  sorry

end OMA.S_mo_315866
