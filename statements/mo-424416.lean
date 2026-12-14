import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Data.Real.Basic

/-! # Compact dual real Lie subalgebra k ⊕ ip inside the complexification g_ℂ
Source: https://mathoverflow.net/questions/424416 (first comment on the question)

Let `L` be a real Lie algebra (`LieRing L`, `LieAlgebra ℝ L`) and let `K, P : Submodule ℝ L`
be `ℝ`-subspaces forming a Cartan-type grading: `[K, K] ⊆ K`, `[K, P] ⊆ P`, and `[P, P] ⊆ K`.
Model the complexification `L_ℂ` as `L × L` with bracket
`cBracket (x₁, y₁) (x₂, y₂) = (⁅x₁, x₂⁆ - ⁅y₁, y₂⁆, ⁅x₁, y₂⁆ + ⁅y₁, x₂⁆)`.
Then `cBracket` defines a real Lie bracket on `L × L` (ℝ-bilinear, alternating, and
satisfying the Jacobi identity), and `K ⊕ iP = {(x, y) : L × L | x ∈ K ∧ y ∈ P}` is
an `ℝ`-subspace closed under `cBracket` (hence a real Lie subalgebra of `L_ℂ`).

Credit: @yhay81

This formalizes the remark in the first comment that `k ⊕ ip` is a real Lie subalgebra
inside the complexification `g_ℂ`; it does not formalize compactness of the
corresponding Lie group `U ⊂ G(ℂ)` or the existence of a `U`-invariant Hermitian metric
on `V ⊗ ℂ`.
-/

namespace OMA.S_mo_424416

def cBracket {L : Type} [LieRing L] (a b : L × L) : L × L :=
  (⁅a.1, b.1⁆ - ⁅a.2, b.2⁆, ⁅a.1, b.2⁆ + ⁅a.2, b.1⁆)

theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (K P : Submodule ℝ L),
      (∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ K) →
      (∀ x ∈ K, ∀ y ∈ P, ⁅x, y⁆ ∈ P) →
      (∀ x ∈ P, ∀ y ∈ P, ⁅x, y⁆ ∈ K) →
      (∀ a b c : L × L, cBracket (a + b) c = cBracket a c + cBracket b c) ∧
      (∀ a b c : L × L, cBracket a (b + c) = cBracket a b + cBracket a c) ∧
      (∀ (r : ℝ) (a b : L × L), cBracket (r • a) b = r • cBracket a b) ∧
      (∀ (r : ℝ) (a b : L × L), cBracket a (r • b) = r • cBracket a b) ∧
      (∀ a : L × L, cBracket a a = 0) ∧
      (∀ a b c : L × L,
        cBracket a (cBracket b c) + cBracket b (cBracket c a) + cBracket c (cBracket a b) = 0) ∧
      (∀ a b : L × L, a.1 ∈ K → a.2 ∈ P → b.1 ∈ K → b.2 ∈ P →
        (cBracket a b).1 ∈ K ∧ (cBracket a b).2 ∈ P) := by
  sorry

end OMA.S_mo_424416
