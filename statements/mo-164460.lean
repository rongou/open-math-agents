import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Automorphisms of Nilmanifolds

Source: https://mathoverflow.net/questions/164460

Given an `n`-dimensional rational Lie algebra `(ℚⁿ, br)` (specified by a `ℚ`-bilinear
alternating bracket satisfying the Jacobi identity) and any `ℚ`-linear automorphism
`A : ℚⁿ ≃ₗ[ℚ] ℚⁿ` preserving the standard integer lattice `ℤⁿ` (with no hyperbolicity
assumption needed), and any positive integer denominator `D` (for instance a common
denominator of Baker-Campbell-Hausdorff coefficients), there exists a positive integer
`M > 0` such that the scaled uniform sublattice `Γ₀ = M · ℤⁿ ⊆ ℤⁿ`:
1. is a `ℤ`-Lie subalgebra (closed under addition, negation, and the Lie bracket `br`);
2. is preserved by `A` (`A(Γ₀) = Γ₀`, already for `m = 1` without hyperbolicity);
3. is closed under `(p / q) · br u v` for every `p : ℤ` and `q ∣ D` (closing `Γ₀`
   under the Baker-Campbell-Hausdorff group law).

Credit: @yhay81
-/

namespace OMA.S_mo_164460

/-- The scaled integer lattice `M · ℤⁿ ⊆ ℚⁿ`. -/
def scaledLattice (n M : ℕ) : Set (Fin n → ℚ) :=
  { v : Fin n → ℚ | ∀ i : Fin n, ∃ z : ℤ, v i = (M : ℚ) * (z : ℚ) }

/-- Hyperbolicity is unnecessary: for any rational Lie algebra `(ℚⁿ, br)`, any `ℚ`-linear
automorphism `A` preserving `ℤⁿ`, and any positive BCH denominator bound `D > 0`, there
exists `M > 0` such that `Γ₀ = M · ℤⁿ` is an `A`-invariant `ℤ`-Lie subalgebra closed
under `(p / q) • br u v` for every `p : ℤ` and `q ∣ D`. -/
theorem main :
    ∀ (n : ℕ) (br : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)),
      (∀ x, br x x = 0) →
      (∀ x y z, br x (br y z) + br y (br z x) + br z (br x y) = 0) →
      ∀ (A : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)),
      (∀ v, v ∈ scaledLattice n 1 ↔ A v ∈ scaledLattice n 1) →
      ∀ (D : ℕ), 0 < D →
      ∃ M : ℕ, 0 < M ∧
        (0 ∈ scaledLattice n M) ∧
        (∀ u ∈ scaledLattice n M, ∀ v ∈ scaledLattice n M, u + v ∈ scaledLattice n M) ∧
        (∀ u ∈ scaledLattice n M, -u ∈ scaledLattice n M) ∧
        (∀ u ∈ scaledLattice n M, ∀ v ∈ scaledLattice n M, br u v ∈ scaledLattice n M) ∧
        (∀ v, v ∈ scaledLattice n M ↔ A v ∈ scaledLattice n M) ∧
        (∀ u ∈ scaledLattice n M, ∀ v ∈ scaledLattice n M,
          ∀ (p : ℤ) (q : ℕ), q ∣ D → ((p : ℚ) / (q : ℚ)) • br u v ∈ scaledLattice n M) := by
  sorry

end OMA.S_mo_164460
