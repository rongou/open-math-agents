import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Every group algebra admits an involutory anti-automorphism

Source: https://mathoverflow.net/questions/365136 (comments on the unanswered question).

In the discussion of group von Neumann algebras $L(G)$ and non-group $\mathrm{II}_1$ factors,
the comments note that every group algebra / group factor $L(G)$ is anti-isomorphic to itself
(in fact via an involutory anti-automorphism sending each group element $g$ to $g^{-1}$).

Here we formalize the algebraic version for any group `G` and any commutative ring `k`: there
exists a `k`-algebra isomorphism `e : MonoidAlgebra k G ≃ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ`
(an anti-automorphism of the group algebra `k[G]`) sending `MonoidAlgebra.single g c` to
`MulOpposite.op (MonoidAlgebra.single g⁻¹ c)`, which is involutory
(`MulOpposite.unop (e (MulOpposite.unop (e x))) = x`).

Credit: @yhay81

Not stated here: von Neumann group factors $L(G)$, Connes's construction of a $\mathrm{II}_1$
factor not anti-isomorphic to itself, or Jones's example without involutory anti-automorphisms.
-/

namespace OMA.S_mo_365136

/-- Every group algebra `MonoidAlgebra k G` is `k`-algebra anti-isomorphic to itself via an
involutory anti-automorphism sending `g ↦ g⁻¹`. -/
theorem main :
    ∀ (k G : Type*) [CommRing k] [Group G],
      ∃ e : MonoidAlgebra k G ≃ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ,
        (∀ (g : G) (c : k),
          e (MonoidAlgebra.single g c) = MulOpposite.op (MonoidAlgebra.single g⁻¹ c)) ∧
        (∀ x : MonoidAlgebra k G, MulOpposite.unop (e (MulOpposite.unop (e x))) = x) := by
  sorry

end OMA.S_mo_365136
