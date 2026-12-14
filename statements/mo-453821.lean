import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-! # Depth of the reduced subfactor
Source: https://mathoverflow.net/questions/453821
Credit: @yhay81

For a `*-ring` `M` and a self-adjoint projection `p : M` (`p * p = p` and
`star p = p`), the reduced (corner) algebra `pMp = {x : M // p * x * p = x}`
inherits a unital `*-ring` structure with multiplicative identity `p` and
inherited `0`, `+`, `-`, `*`, and `star`. Moreover, if `N ⊆ M` is a `*-closed`
subring containing `p`, then the reduced subset `pNp = {x : pMp | x.val ∈ N}`
forms a unital `*-closed` subring of `pMp` (and `p` commutes with every
element of `pMp`, acting as two-sided identity).
-/
namespace OMA.S_mo_453821

theorem main :
    ∀ (M : Type) [Ring M] [StarRing M] (p : M),
      p * p = p → star p = p →
      let C := {x : M // p * x * p = x}
      ∃ (instR : Ring C) (instS : @StarRing C instR.toNonUnitalNonAssocSemiring),
        (@Zero.zero C instR.toZero).val = 0 ∧
        (@One.one C instR.toOne).val = p ∧
        (∀ x y : C, (@Add.add C instR.toAdd x y).val = x.val + y.val) ∧
        (∀ x y : C, (@Mul.mul C instR.toMul x y).val = x.val * y.val) ∧
        (∀ x : C, (@Star.star C instS.toStar x).val = star x.val) ∧
        (∀ x : C, p * x.val = x.val ∧ x.val * p = x.val) ∧
        (∀ (N : Subring M), (∀ y ∈ N, star y ∈ N) → p ∈ N →
          ∃ S : @Subring C instR.toNonAssocRing,
            (∀ x : C, x ∈ S ↔ x.val ∈ N) ∧
            (∀ x : C, x ∈ S → @Star.star C instS.toStar x ∈ S)) := by
  sorry

end OMA.S_mo_453821
