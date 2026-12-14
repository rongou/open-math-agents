import Mathlib

/-!
# Does $\lambda$-completion of $\kappa$-Boolean algebras preserve monomorphisms?

Source: https://mathoverflow.net/questions/272081 (Ronnie, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Let `κ ≤ λ` be infinite regular cardinals. Does the free `λ`-completion functor
`F_κ^λ` from the category of `κ`-complete Boolean algebras to the category of `λ`-complete
Boolean algebras preserve monomorphisms? In other words, if `A ⊆ B` is a sub-`κ`-complete
Boolean algebra, is the canonical `λ`-homomorphism `F_κ^λ(A) → F_κ^λ(B)` injective?"
The author adds in a comment: "By `κ`-complete, I meant joins of `< κ` elements."

`main` states the positive answer.

Reading choices, where the source leaves something implicit:
* A Boolean algebra is `κ`-complete when every subset of cardinality `< κ` has a supremum
  (then it also has an infimum, by complementation). A `κ`-homomorphism is a homomorphism of
  Boolean algebras (a bounded lattice homomorphism, which then preserves complements) that
  preserves the suprema of subsets of cardinality `< κ`.
* "`A ⊆ B` is a sub-`κ`-complete Boolean algebra" is given by an injective `κ`-homomorphism
  `i : A → B`.
* The free `λ`-completion `F_κ^λ(A)` is given by its universal property: a `λ`-complete Boolean
  algebra `FA` with a `κ`-homomorphism `ηA : A → FA` such that every `κ`-homomorphism from `A`
  to a `λ`-complete Boolean algebra `D` factors as `h ∘ ηA` for a unique `λ`-homomorphism
  `h : FA → D`. The algebras `D` range over the same universe as `A`, which contains the free
  completion. The canonical map `F_κ^λ(A) → F_κ^λ(B)` is the `λ`-homomorphism `h` with
  `h ∘ ηA = ηB ∘ i`.

Status (not part of the statement): no answer was posted. The source proves that the answer
is yes for `κ = ℵ₀`, using that complete Boolean algebras are injective.
-/

namespace OMA.S_mo_272081

open Cardinal

universe u

/-- `A` is `κ`-complete: every subset of cardinality `< κ` has a supremum. -/
def IsComplete (κ : Cardinal.{u}) (A : Type u) [BooleanAlgebra A] : Prop :=
  ∀ s : Set A, #s < κ → ∃ a, IsLUB s a

/-- `f` is a `κ`-homomorphism: it preserves the suprema of subsets of cardinality `< κ`. -/
def IsHom (κ : Cardinal.{u}) {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) : Prop :=
  ∀ (s : Set A) (a : A), #s < κ → IsLUB s a → IsLUB (f '' s) (f a)

/-- `η : A → F` exhibits `F` as the free `λ`-completion of the `κ`-complete Boolean algebra
`A`. -/
def IsFreeCompletion (κ l : Cardinal.{u}) {A F : Type u} [BooleanAlgebra A] [BooleanAlgebra F]
    (η : BoundedLatticeHom A F) : Prop :=
  IsComplete l F ∧ IsHom κ η ∧
    ∀ (D : Type u) [BooleanAlgebra D], IsComplete l D →
      ∀ g : BoundedLatticeHom A D, IsHom κ g →
        ∃! h : BoundedLatticeHom F D, IsHom l h ∧ h.comp η = g

theorem main :
    ∀ (κ l : Cardinal.{u}), κ.IsRegular → l.IsRegular → κ ≤ l →
      ∀ (A B FA FB : Type u) [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra FA]
        [BooleanAlgebra FB] (i : BoundedLatticeHom A B) (ηA : BoundedLatticeHom A FA)
        (ηB : BoundedLatticeHom B FB) (h : BoundedLatticeHom FA FB),
        IsComplete κ A → IsComplete κ B → IsHom κ i → Function.Injective i →
        IsFreeCompletion κ l ηA → IsFreeCompletion κ l ηB →
        IsHom l h → h.comp ηA = ηB.comp i →
        Function.Injective h := by
  sorry

end OMA.S_mo_272081
