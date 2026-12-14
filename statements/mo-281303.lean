import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-!
# Eventual vanishing of Hochschild homology of symmetric algebras

Source: https://mathoverflow.net/questions/281303
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states the first question for symmetric finite-dimensional algebras.
For such an algebra the symmetrizing form identifies the regular bimodule
with its linear dual. In particular Hochschild homology vanishes in a
degree exactly when Hochschild cohomology does in that degree.
-/

namespace OMA.S_mo_281303

open CategoryTheory
open scoped TensorProduct

universe u

/-- A symmetrizing trace gives a nondegenerate pairing (a, b) ↦ tr (a * b). -/
def HasSymmetrizingTrace (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ tr : A →ₗ[k] k, (∀ a b : A, tr (a * b) = tr (b * a)) ∧
    ∀ a : A, (∀ b : A, tr (a * b) = 0) → a = 0

/-- Hochschild cohomology as self-Ext of the regular bimodule. -/
def HochschildCohomology (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (n : ℕ) : Type u :=
  letI : Module (A ⊗[k] Aᵐᵒᵖ) A := instModuleTensorProductMop k A
  let M := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A
  Abelian.Ext M M n

theorem main :
    ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A],
      HasSymmetrizingTrace k A →
      (∃ N : ℕ, ∀ n ≥ N, Subsingleton (HochschildCohomology k A n)) →
      ∀ n > 0, Subsingleton (HochschildCohomology k A n) := by
  sorry

end OMA.S_mo_281303
