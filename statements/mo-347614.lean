import Mathlib

/-!
# Elliptic curves with exactly one rational point over global fields

Source: https://mathoverflow.net/questions/347614
Credit: @romechenko

The two conjuncts are the number field case and the finite-field
function field case. The point at infinity is included in Mathlib's
affine point type. The number field case is Mazur–Rubin, Theorem 1.1
(https://arxiv.org/abs/0904.3709).
-/

namespace OMA.S_mo_347614

def HasOnePointCurve (K : Type) [Field K] : Prop :=
  ∃ W : WeierstrassCurve K, W.IsElliptic ∧ ∀ P : W.toAffine.Point, P = 0

theorem main :
    (∀ (K : Type) [Field K] [NumberField K], HasOnePointCurve K) ∧
    (∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra (RatFunc k) K],
      FunctionField k K → HasOnePointCurve K) := by
  sorry

end OMA.S_mo_347614
