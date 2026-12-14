import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic

namespace OMA.S_mo_229930

/--
MathOverflow 229930: Curvature Characterization of Homogeneous Spaces.

Answers OP's specific question affirmatively: the curvature-derivative condition
`(∇_X R)(Y, X) X = 0` for all `X, Y` forces `∇ R = 0` identically (so the
Riemannian manifold is locally symmetric, and in particular locally homogeneous).

For any real vector space `V` and any 5-linear tensor `T : V → V → V → V → V → ℝ`
(modeling `T(A, B, C, D, E) = ⟨(∇_A R)(B, C) D, E⟩`) satisfying the symmetries of
`∇ R`:
- skew-symmetry in slots `(2, 3)` and `(4, 5)`,
- pair symmetry `T(A, B, C, D, E) = T(A, D, E, B, C)`,
- first Bianchi identity in slots `(2, 3, 4)`,
- second Bianchi identity in slots `(1, 2, 3)`,
if `T(X, Y, X, X, W) = 0` for all `X, Y, W : V`, then `T(A, B, C, D, E) = 0` for
all `A, B, C, D, E : V`.

Credit: @yhay81
-/
theorem main :
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
      (T : V → V → V → V → V → ℝ),
      (∀ a₁ a₂ b c d e, T (a₁ + a₂) b c d e = T a₁ b c d e + T a₂ b c d e) →
      (∀ a b c₁ c₂ d e, T a b (c₁ + c₂) d e = T a b c₁ d e + T a b c₂ d e) →
      (∀ a b c d₁ d₂ e, T a b c (d₁ + d₂) e = T a b c d₁ e + T a b c d₂ e) →
      (∀ a b c d e, T a c b d e = -T a b c d e) →
      (∀ a b c d e, T a b c e d = -T a b c d e) →
      (∀ a b c d e, T a d e b c = T a b c d e) →
      (∀ a b c d e, T a b c d e + T a c d b e + T a d b c e = 0) →
      (∀ a b c d e, T a b c d e + T b c a d e + T c a b d e = 0) →
      (∀ x y w, T x y x x w = 0) →
      ∀ a b c d e : V, T a b c d e = 0 := by
  sorry

end OMA.S_mo_229930
