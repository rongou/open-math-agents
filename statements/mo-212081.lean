import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Abelian group object structure on TrivSqZeroExt R M in CommRing / R

Source: https://mathoverflow.net/questions/212081 (comment on the question).

In a comment on the question about Lawvere theories for commutative algebras and modules, a
commenter recalls Beck's theorem that the category of `R`-modules is equivalent to the category of
abelian group objects in the slice category `CommRing / R` (via the trivial square-zero extension
`R ⊕ M` over `R`). Here we formalize the abelian group object structure on `A = TrivSqZeroExt R M`
over `R`:
1. The fiber product `fiberProd R M = {(x, y) : A × A | fst x = fst y}` is a subring of `A × A`.
2. Addition `(r, m₁), (r, m₂) ↦ (r, m₁ + m₂)` is a ring homomorphism `addHom : fiberProd R M →+* A`
   over `R`, and negation `(r, m) ↦ (r, -m)` is a ring homomorphism `negHom : A →+* A` over `R`.
3. Together with the zero section `inl : R →+* A`, they satisfy the identity, inverse, and
   commutativity laws of an abelian group object in `CommRing / R`.

Credit: @yhay81

Not stated here: the full categorical equivalence between `Mod_R` and `Ab(CommRing / R)`,
Lawvere theories `T^{lin}_R` and `T^{poly}_R`, and Durov's generalized rings.
-/

namespace OMA.S_mo_212081

/-- The fiber product `A ×_R A` of `A = TrivSqZeroExt R M` with itself over `R`, as a subring of
`A × A`. -/
def fiberProd (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    Subring (TrivSqZeroExt R M × TrivSqZeroExt R M) where
  carrier := {p | TrivSqZeroExt.fst p.1 = TrivSqZeroExt.fst p.2}
  mul_mem' := by
    intro a b ha hb
    change TrivSqZeroExt.fst (a.1 * b.1) = TrivSqZeroExt.fst (a.2 * b.2)
    change TrivSqZeroExt.fst a.1 = TrivSqZeroExt.fst a.2 at ha
    change TrivSqZeroExt.fst b.1 = TrivSqZeroExt.fst b.2 at hb
    simp [ha, hb]
  one_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change TrivSqZeroExt.fst (a.1 + b.1) = TrivSqZeroExt.fst (a.2 + b.2)
    change TrivSqZeroExt.fst a.1 = TrivSqZeroExt.fst a.2 at ha
    change TrivSqZeroExt.fst b.1 = TrivSqZeroExt.fst b.2 at hb
    simp [ha, hb]
  zero_mem' := rfl
  neg_mem' := by
    intro a ha
    change TrivSqZeroExt.fst (-a.1) = TrivSqZeroExt.fst (-a.2)
    change TrivSqZeroExt.fst a.1 = TrivSqZeroExt.fst a.2 at ha
    simp [ha]

/-- For any commutative ring `R` and `R`-module `M`, `TrivSqZeroExt R M` carries ring homomorphisms
`addHom : fiberProd R M →+* TrivSqZeroExt R M` and `negHom : TrivSqZeroExt R M →+* TrivSqZeroExt R M`
over `R` satisfying the abelian group object axioms with zero section `TrivSqZeroExt.inl`. -/
theorem main :
    ∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
      [Module Rᵐᵒᵖ M] [IsCentralScalar R M],
      ∃ (addHom : fiberProd R M →+* TrivSqZeroExt R M)
        (negHom : TrivSqZeroExt R M →+* TrivSqZeroExt R M),
        (∀ p : fiberProd R M,
          TrivSqZeroExt.fst (addHom p) = TrivSqZeroExt.fst p.1.1 ∧
          TrivSqZeroExt.snd (addHom p) = TrivSqZeroExt.snd p.1.1 + TrivSqZeroExt.snd p.1.2) ∧
        (∀ x : TrivSqZeroExt R M,
          TrivSqZeroExt.fst (negHom x) = TrivSqZeroExt.fst x ∧
          TrivSqZeroExt.snd (negHom x) = -TrivSqZeroExt.snd x) ∧
        (∀ x : TrivSqZeroExt R M,
          addHom ⟨(x, TrivSqZeroExt.inl (TrivSqZeroExt.fst x)), by simp [fiberProd]⟩ = x) ∧
        (∀ (x : TrivSqZeroExt R M) (h : TrivSqZeroExt.fst x = TrivSqZeroExt.fst (negHom x)),
          addHom ⟨(x, negHom x), h⟩ =
            TrivSqZeroExt.inl (TrivSqZeroExt.fst x)) ∧
        (∀ (x y : TrivSqZeroExt R M) (h : TrivSqZeroExt.fst x = TrivSqZeroExt.fst y),
          addHom ⟨(x, y), h⟩ = addHom ⟨(y, x), h.symm⟩) := by
  sorry

end OMA.S_mo_212081
