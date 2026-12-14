import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Augmented `k`-algebra with nilpotent augmentation ideal is a local ring

Source: https://mathoverflow.net/questions/450827, question body ("let $A$ be a local
Artinian $k$-algebra, say, $A = k \oplus I$ where $I$ is an ideal such that $I^2 = 0$").

We formalize the commutative-algebraic fact behind this description: for any field `k`,
commutative `k`-algebra `A`, ideal `I : Ideal A` consisting of nilpotent elements
(`∀ x ∈ I, IsNilpotent x`), and `k`-algebra augmentation `p : A →ₐ[k] k` with
`RingHom.ker p.toRingHom = I` (so `A = k ⊕ I`), `A` is a local ring (`IsLocalRing A`)
whose unique maximal ideal is `I`.

Credit: @yhay81

Not stated here: the main algebraic-geometry question on obstructions to deforming a
subscheme `Y ⊂ X` compatibly with a flat deformation of `X`.
-/

namespace OMA.S_mo_450827

theorem main :
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A]
      (I : Ideal A) (p : A →ₐ[k] k),
      RingHom.ker p.toRingHom = I →
      (∀ x ∈ I, IsNilpotent x) →
        ∃ hloc : IsLocalRing A, @IsLocalRing.maximalIdeal A _ hloc = I := by
  sorry

end OMA.S_mo_450827
