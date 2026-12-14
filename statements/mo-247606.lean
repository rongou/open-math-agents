import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# When are homotopy colimits in Cat colimits in Cat_∞?

Source: https://mathoverflow.net/questions/247606
Credit: @yhay81

The question starts from the classical fact that the nerve functor
`N : Cat ⥤ SSet` admits a left adjoint `Ho : SSet ⥤ Cat`, embeds `Cat`
fully faithfully into `SSet`, and as a right adjoint preserves all limits.
We formalize the existence of the adjunction `Ho ⊣ N`, the full faithfulness
of `nerveFunctor`, and the fact that `nerveFunctor` (and more generally any
right adjoint functor) preserves all limits.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_247606

theorem main :
    Nonempty (SSet.hoFunctor.{0} ⊣ nerveFunctor.{0, 0}) ∧
    Nonempty (nerveFunctor.{0, 0}.FullyFaithful) ∧
    PreservesLimits (nerveFunctor.{0, 0}) ∧
    (∀ (C D : Type) [SmallCategory C] [SmallCategory D]
      (L : C ⥤ D) (R : D ⥤ C), Nonempty (L ⊣ R) → PreservesLimits R) := by
  sorry

end OMA.S_mo_247606
