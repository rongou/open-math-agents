import Mathlib

/-!
# A quotient of V⁴ by the relations of two group elements

Source: https://arxiv.org/abs/2101.06276, the Lemma in the section with the detailed
computations (file `detail.tex`) (Andrei Căldăraru and Shengyuan Huang, "The cup product in
orbifold Hochschild cohomology")

Suppose `V` is a finite dimensional representation of a finite group `G` over a field of
characteristic `0`, and let `g, h ∈ G`. Then the quotient of `V ⊕ V ⊕ V ⊕ V` by the relations
`(v, v, v, v)`, `(v, gv, 0, 0)` and `(0, 0, v, hv)` is isomorphic to
`V_g ⊕ V_h ⊕ V / (V^g + V^h)`.

Conventions: as in the paper's proof, `V_g` is the quotient of `V` by the relations `v - gv`
(that is, by the range of `ρ g - 1`), and `V^g` is the subspace of `g`-fixed vectors (the kernel
of `ρ g - 1`). The quotient is by the subspace `W` spanned by the three families of relations,
and "isomorphic" means isomorphic as `K`-vector spaces.

Credit: @yhay81

Not stated: the paper's results on the cup product in orbifold Hochschild cohomology.
-/

namespace OMA.S_arxiv_2101_06276

/-- The relations `(v, v, v, v)`, `(v, gv, 0, 0)`, `(0, 0, v, hv)`. -/
def rel {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (g h : G) : Set (V × V × V × V) :=
  {x | ∃ v : V, x = (v, v, v, v) ∨ x = (v, ρ g v, 0, 0) ∨ x = (0, 0, v, ρ h v)}

theorem main : ∀ (K G V : Type) [Field K] [CharZero K] [Group G] [Finite G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) (g h : G),
    Nonempty (((V × V × V × V) ⧸ Submodule.span K (rel ρ g h)) ≃ₗ[K]
      (V ⧸ LinearMap.range (ρ g - 1)) × (V ⧸ LinearMap.range (ρ h - 1)) ×
        (V ⧸ (LinearMap.ker (ρ g - 1) ⊔ LinearMap.ker (ρ h - 1)))) := by
  sorry

end OMA.S_arxiv_2101_06276
