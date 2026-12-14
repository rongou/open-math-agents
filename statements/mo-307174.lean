import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

/-! # Non-splitting of S^2(n^*) as a Borel representation for SL_3(ℂ)
Source: https://mathoverflow.net/questions/307174
Credit: @yhay81

The question considers G = SL_3(ℂ), its upper-triangular Borel subgroup B = HN, and
the nilradical n = Lie(N) of strictly upper-triangular 3×3 complex matrices, asking
whether S^2(n^*) decomposes into a direct sum of 1-dimensional B-representations
(so that the associated vector bundle on G/B splits into line bundles).
As explained in the top answer/comment, the answer is no: B is not semisimple and
the unipotent subgroup N acts nontrivially on n, so S^2(n^*) does not split into
1-dimensional B-representations. We represent S^2(n^*) concretely as symmetric
bilinear forms on n with the coadjoint B-action (g · Q)(X, Y) = Q(g⁻¹ X g, g⁻¹ Y g),
state the claim that S^2(n^*) is spanned by 1-dimensional B-invariant subspaces,
and disprove it.
-/
namespace OMA.S_mo_307174

theorem main :
    ∃ (n : ℕ) (Q : Fin n → Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ → ℂ),
      (∀ k, ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ, Q k X Y = Q k Y X) ∧
      (∀ k, ∀ X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℂ, Q k (X₁ + X₂) Y = Q k X₁ Y + Q k X₂ Y) ∧
      (∀ k, ∀ (c : ℂ) (X Y : Matrix (Fin 3) (Fin 3) ℂ), Q k (c • X) Y = c * Q k X Y) ∧
      (∀ k, ∀ g ginv : Matrix (Fin 3) (Fin 3) ℂ,
        g.det = 1 → (∀ i j : Fin 3, j < i → g i j = 0) →
        g * ginv = 1 → ginv * g = 1 →
        ∃ lam : ℂ, ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
          (∀ i j : Fin 3, j ≤ i → X i j = 0) →
          (∀ i j : Fin 3, j ≤ i → Y i j = 0) →
          Q k (ginv * X * g) (ginv * Y * g) = lam * Q k X Y) ∧
      (∀ R : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ → ℂ,
        (∀ X Y, R X Y = R Y X) →
        (∀ X₁ X₂ Y, R (X₁ + X₂) Y = R X₁ Y + R X₂ Y) →
        (∀ (c : ℂ) X Y, R (c • X) Y = c * R X Y) →
        ∃ c : Fin n → ℂ, ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
          (∀ i j : Fin 3, j ≤ i → X i j = 0) →
          (∀ i j : Fin 3, j ≤ i → Y i j = 0) →
          R X Y = ∑ k : Fin n, c k * Q k X Y) := by
  sorry

end OMA.S_mo_307174
