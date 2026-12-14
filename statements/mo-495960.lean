import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Conditions on the unit and counit of a geometric morphism (MO 495960)

For an adjunction `fStar ⊣ fLower` between balanced categories (in particular, any geometric
morphism between topoi), we characterize componentwise epic counit (`fLower.Faithful`),
componentwise monic unit (`fStar.Faithful`), show that either a componentwise epic unit or a
componentwise monic counit forces the adjunction to be idempotent, and prove that the 16
combinations of componentwise `(unit, counit)` statuses split into exactly 4 impossible cells
and 12 realizable cells, each realized by a geometric morphism (finite-limit-preserving left
adjoint) between presheaf topoi `C ⥤ Type` and `D ⥤ Type`.
-/

namespace OMA.S_mo_495960

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

/-- The four mutually exclusive componentwise mono/epi/iso statuses of a natural transformation
into a balanced category. -/
inductive NatStatus where
  | isIso
  | strictMono
  | strictEpi
  | neither

/-- A natural transformation satisfies a given componentwise mono/epi/iso status. -/
def SatisfiesStatus {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (α : F ⟶ G) : NatStatus → Prop
  | .isIso => ∀ X, IsIso (α.app X)
  | .strictMono => (∀ X, Mono (α.app X)) ∧ ¬(∀ X, Epi (α.app X))
  | .strictEpi => ¬(∀ X, Mono (α.app X)) ∧ (∀ X, Epi (α.app X))
  | .neither => ¬(∀ X, Mono (α.app X)) ∧ ¬(∀ X, Epi (α.app X))

/-- An adjunction `fStar ⊣ fLower` is idempotent when all four whiskered unit/counit
transformations `η fLower`, `fLower ε`, `fStar η`, and `ε fStar` are componentwise
isomorphisms. -/
def IsIdempotentAdj {E : Type u₁} [Category.{v₁} E] {F : Type u₂} [Category.{v₂} F]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower) : Prop :=
  (∀ Y, IsIso (adj.unit.app (fLower.obj Y))) ∧
  (∀ Y, IsIso (fLower.map (adj.counit.app Y))) ∧
  (∀ X, IsIso (fStar.map (adj.unit.app X))) ∧
  (∀ X, IsIso (adj.counit.app (fStar.obj X)))

/-- Exactly 12 of the 16 pairs of componentwise `(unit, counit)` statuses are possible for
an adjunction between balanced categories: `(strictMono, isIso)`, `(strictMono, strictMono)`,
`(isIso, strictEpi)`, and `(strictEpi, strictEpi)` are forbidden. -/
def Allowed (sη sε : NatStatus) : Prop :=
  ¬((sη = .strictMono ∧ (sε = .isIso ∨ sε = .strictMono)) ∨
    ((sη = .isIso ∨ sη = .strictEpi) ∧ sε = .strictEpi))

theorem main :
    (∀ (E F : Type 1) [Category.{0, 1} E] [Category.{0, 1} F] [Balanced E] [Balanced F]
      (fStar : E ⥤ F) (fLower : F ⥤ E) (adj : fStar ⊣ fLower),
      ((∀ Y, Epi (adj.counit.app Y)) ↔ fLower.Faithful) ∧
      ((∀ X, Mono (adj.unit.app X)) ↔ fStar.Faithful) ∧
      ((∀ X, Epi (adj.unit.app X)) → IsIdempotentAdj adj) ∧
      ((∀ Y, Mono (adj.counit.app Y)) → IsIdempotentAdj adj) ∧
      (∀ sη sε, SatisfiesStatus adj.unit sη → SatisfiesStatus adj.counit sε →
        Allowed sη sε)) ∧
    (∀ sη sε : NatStatus,
      Allowed sη sε ↔
        ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
          (fStar : (C ⥤ Type) ⥤ (D ⥤ Type)) (fLower : (D ⥤ Type) ⥤ (C ⥤ Type))
          (adj : fStar ⊣ fLower),
          PreservesFiniteLimits fStar ∧
          SatisfiesStatus adj.unit sη ∧
          SatisfiesStatus adj.counit sε) := by
  sorry

end OMA.S_mo_495960
