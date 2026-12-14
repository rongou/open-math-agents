import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Adjoint quotient G / Z(G) embeds as a normal subgroup of Aut(G)

Source: https://mathoverflow.net/questions/424658 (question body).

The question considers the adjoint quotient `G / Centre(G)` acting by automorphisms and asks when
it exhausts the connected restricted-Lie-algebra automorphism group of `Lie(G)` in positive
characteristic. Here we formalize the foundational group-theoretic embedding for an arbitrary
group `G`:
1. The kernel of the conjugation homomorphism `MulAut.conj : G →* MulAut G` equals
   `Subgroup.center G`.
2. It induces an injective group homomorphism `Φ : (G ⧸ Subgroup.center G) →* MulAut G` whose
   range equals the inner automorphism subgroup `(MulAut.conj (G := G)).range`.
3. The inner automorphism subgroup `(MulAut.conj (G := G)).range` is a normal subgroup of
   `MulAut G` (since `φ * MulAut.conj g * φ⁻¹ = MulAut.conj (φ g)` for every `φ : MulAut G`).

Credit: @yhay81

Not stated here: reductive algebraic groups over fields of positive characteristic, restricted
Lie algebra automorphisms of `Lie(G)`, and Steinberg's exotic automorphisms in characteristics
2 and 3.
-/

namespace OMA.S_mo_424658

/-- For any group `G`, the conjugation homomorphism `MulAut.conj : G →* MulAut G` has kernel
`Subgroup.center G`, induces an injective homomorphism `(G ⧸ Subgroup.center G) →* MulAut G`
onto the inner automorphism subgroup, and this inner automorphism subgroup is normal in
`MulAut G`. -/
theorem main :
    ∀ {G : Type*} [Group G],
      (MulAut.conj (G := G)).ker = Subgroup.center G ∧
      (∃ Φ : (G ⧸ Subgroup.center G) →* MulAut G,
        Function.Injective Φ ∧ Φ.range = (MulAut.conj (G := G)).range) ∧
      (MulAut.conj (G := G)).range.Normal := by
  sorry

end OMA.S_mo_424658
