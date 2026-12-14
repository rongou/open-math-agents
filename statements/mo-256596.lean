import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Algebraic closure of unitary Lie algebra representations under tensor products and subrepresentations

Source: https://mathoverflow.net/questions/256596

Credit: @yhay81

The question asks for a purely algebraic proof (without Haar integration on compact Lie
groups) that finite-dimensional complex representations of a compact real semisimple Lie
algebra are unitarizable. The posted answer (accepted by the asker) constructs unitary
forms algebraically by starting from generating unitary representations and closing under
tensor powers and subrepresentations (such as Schur functors).

We formalize the two algebraic closure steps for any real Lie algebra `g`:
1. **Tensor products:** Given unitary representations of `g` on `ℂ^m` and `ℂ^n` (represented
   by skew-Hermitian Lie algebra homomorphisms `ρV : g →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ` and
   `ρW : g →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ`), the Leibniz tensor-product action
   `ρVW(x) = ρV(x) ⊗ I_n + I_m ⊗ ρW(x)` on `ℂ^{m × n}` is again a Lie algebra representation
   that is skew-Hermitian with respect to the product Hermitian inner product
   `⟪f₁, f₂⟫ = ∑ p, star (f₁ p) * f₂ p`.
2. **Subrepresentations and orthogonal complements:** For any finite-dimensional complex
   inner product space `V` with a skew-Hermitian `g`-action `ρ : g →ₗ[ℝ] (V →ₗ[ℂ] V)` and
   any `g`-invariant `ℂ`-submodule `U ≤ V`, the orthogonal complement `Uᗮ` is also
   `g`-invariant and `U ⊔ Uᗮ = ⊤` (`U ⊓ Uᗮ = ⊥`).
-/

namespace OMA.S_mo_256596

open scoped InnerProductSpace

/-- The standard Hermitian inner product on `α → ℂ`. -/
def stdInner {α : Type} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ i : α, star (u i) * v i

/-- The Leibniz tensor-product matrix `A ⊗ I + I ⊗ B` on `Fin m × Fin n`. -/
def leibnizMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) + (if p.1 = q.1 then B p.2 q.2 else 0)

theorem main :
    (∀ (g : Type) [LieRing g] [LieAlgebra ℝ g] (m n : ℕ)
        (ρV : g →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
        (ρW : g →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
        (_hV_lie : ∀ x y : g, ρV ⁅x, y⁆ = ρV x * ρV y - ρV y * ρV x)
        (_hW_lie : ∀ x y : g, ρW ⁅x, y⁆ = ρW x * ρW y - ρW y * ρW x)
        (_hV_skew : ∀ (x : g) (i j : Fin m), star (ρV x j i) = -ρV x i j)
        (_hW_skew : ∀ (x : g) (i j : Fin n), star (ρW x j i) = -ρW x i j),
        (∀ x y : g,
          leibnizMatrix (ρV ⁅x, y⁆) (ρW ⁅x, y⁆) =
            leibnizMatrix (ρV x) (ρW x) * leibnizMatrix (ρV y) (ρW y) -
            leibnizMatrix (ρV y) (ρW y) * leibnizMatrix (ρV x) (ρW x)) ∧
        (∀ (x : g) (f₁ f₂ : Fin m × Fin n → ℂ),
          stdInner ((leibnizMatrix (ρV x) (ρW x)).mulVec f₁) f₂ +
          stdInner f₁ ((leibnizMatrix (ρV x) (ρW x)).mulVec f₂) = 0)) ∧
    (∀ (g : Type) [LieRing g] [LieAlgebra ℝ g]
        (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        (ρ : g →ₗ[ℝ] (V →ₗ[ℂ] V))
        (_hskew : ∀ (x : g) (u v : V), ⟪ρ x u, v⟫_ℂ + ⟪u, ρ x v⟫_ℂ = 0)
        (U : Submodule ℂ V)
        (_hU : ∀ (x : g) (u : V), u ∈ U → ρ x u ∈ U),
        (∀ (x : g) (v : V), v ∈ Uᗮ → ρ x v ∈ Uᗮ) ∧ U ⊓ Uᗮ = ⊥ ∧ U ⊔ Uᗮ = ⊤) := by
  sorry

end OMA.S_mo_256596
