import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Free–forgetful adjunction for Eilenberg–Moore algebras and limit preservation

Source: https://mathoverflow.net/questions/351003, comments on the question ("takes a monad
T on C and outputs its category of algebras C^T together with the forgetful functor
C^T --> C (which of course has a left adjoint)").

In Mathlib, for a small category `C` (`[Category.{0} C]`) and a monad `T : Monad C`, the
Eilenberg–Moore category of algebras is `T.Algebra`, the free functor is `Monad.free T`,
and the forgetful functor is `Monad.forget T`. We state that `Monad.free T` is left adjoint
to `Monad.forget T` (`Nonempty (Monad.free T ⊣ Monad.forget T)`), and consequently
`Monad.forget T` preserves all small limits (`Limits.PreservesLimits (Monad.forget T)`).

Credit: @yhay81

Not stated here: the semantics–structure adjunction between `κ`-accessible monads and
`κ`-presentable `∞`-categories under/over `C`.
-/

namespace OMA.S_mo_351003

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C : Type) [Category.{0} C] (T : Monad C),
      Nonempty (Monad.free T ⊣ Monad.forget T) ∧
      PreservesLimitsOfSize.{0, 0} (Monad.forget T) := by
  sorry

end OMA.S_mo_351003
