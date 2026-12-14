import Mathlib.Algebra.Algebra.Opposite
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Enveloping algebra modules and bimodules

Source: https://mathoverflow.net/questions/265604, question body ("let $A^e$ be the enveloping
algebra (with module category isomorphic to the category of A-bimodules)").

In Mathlib, for a commutative ring `k` and a `k`-algebra `A`, the enveloping algebra `A^e` is
`A ⊗[k] Aᵐᵒᵖ` (`open scoped TensorProduct`). For a `k`-module `M`, a left `A^e`-module structure
extending the `k`-module structure corresponds to a `k`-algebra homomorphism
`φ : A ⊗[k] Aᵐᵒᵖ →ₐ[k] Module.End k M`, while an `(A, A)`-bimodule structure extending the
`k`-module structure corresponds to a commuting pair of `k`-algebra homomorphisms
`(l : A →ₐ[k] Module.End k M, r : Aᵐᵒᵖ →ₐ[k] Module.End k M)` satisfying
`∀ a b, l a * r b = r b * l a`.

We state the canonical bijection between these two structures, sending `φ` to
`(φ.comp includeLeft, φ.comp includeRight)`.

Credit: @yhay81

Not stated here: the decomposition of `Ext^1_A(D(A), A)` into indecomposables or its
endomorphism ring for hereditary finite-dimensional algebras.
-/

namespace OMA.S_mo_265604

open scoped TensorProduct

theorem main :
    ∀ (k A M : Type) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M],
      ∃ e : (A ⊗[k] Aᵐᵒᵖ →ₐ[k] Module.End k M) ≃
        { p : (A →ₐ[k] Module.End k M) × (Aᵐᵒᵖ →ₐ[k] Module.End k M) //
          ∀ a b, p.1 a * p.2 b = p.2 b * p.1 a },
        ∀ φ, (e φ).1 = (φ.comp Algebra.TensorProduct.includeLeft,
          φ.comp (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := Aᵐᵒᵖ))) := by
  sorry

end OMA.S_mo_265604
