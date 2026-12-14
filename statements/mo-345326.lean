import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations

/-!
# Maximality of the augmentation ideal and `k`-linear splitting of `I → I / I²`

Source: https://mathoverflow.net/questions/345326, question body and comment
("The augmentation ideal `I` of `G` is the kernel of this map [`ε : k[G] → k`], and thus is a
maximal ideal"; "If `G` is abelian, then there is a splitting, since the `G` action is trivial.").

We formalize both algebraic statements for any field `k`, commutative `k`-algebra `A`, and
augmentation `k`-algebra homomorphism `ε : A →ₐ[k] k` with augmentation ideal
`I := RingHom.ker ε.toRingHom`:
1. `I` is a maximal ideal of `A` (`I.IsMaximal`).
2. The canonical `k`-linear quotient map `I →ₗ[k] I ⧸ ((I ^ 2).comap I.subtype).restrictScalars k`
   admits a `k`-linear right inverse `s` (hence splits as a `G`-module homomorphism whenever `G`
   acts trivially, as in the abelian case).

Credit: @yhay81

Not stated here: non-abelian affine algebraic groups, the coadjoint action on `I / I² = 𝔤*`,
and conditions weaker than reductivity for a `G`-equivariant splitting.
-/

namespace OMA.S_mo_345326

/-- For any augmentation `ε : A →ₐ[k] k` of a commutative `k`-algebra over a field `k`,
`I = ker ε` is maximal and the canonical `k`-linear projection `I → I / I²` admits a
`k`-linear section. -/
theorem main :
    ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] (ε : A →ₐ[k] k),
      let I : Ideal A := RingHom.ker ε.toRingHom
      let I2 : Submodule k I := (Submodule.comap I.subtype (I ^ 2)).restrictScalars k
      I.IsMaximal ∧
      ∃ s : (I ⧸ I2) →ₗ[k] I, (Submodule.mkQ I2).comp s = LinearMap.id := by
  sorry

end OMA.S_mo_345326
