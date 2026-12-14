import OMAStatements.S_mo_379974

open OMA.S_mo_379974

namespace OMA.P_mo_379974
open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def mulC : Classes C → Classes C → Classes C :=
  Quotient.map₂ (fun A B => A ⊗ B)
    (fun _ _ h _ _ h' => ⟨tensorIso (Classical.choice h) (Classical.choice h')⟩)

instance monoidC : Monoid (Classes C) where
  mul := mulC
  one := cls (𝟙_ C)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound ⟨α_ a b c⟩
  one_mul := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨λ_ a⟩
  mul_one := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨ρ_ a⟩

theorem cls_mul (A B : C) : cls (A ⊗ B) = cls A * cls B := rfl

theorem cls_eq_iff (A B : C) : cls A = cls B ↔ Nonempty (A ≅ B) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem isUnit_cls (X : C) : IsUnit (cls X) ↔ TensorUnitLike X := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨y, h1, h2⟩
    induction y using Quotient.inductionOn with
    | h Y =>
      have e1 : cls (X ⊗ Y) = cls (𝟙_ C) := h1
      have e2 : cls (Y ⊗ X) = cls (𝟙_ C) := h2
      exact ⟨Y, (cls_eq_iff _ _).1 e1, (cls_eq_iff _ _).1 e2⟩
  · rintro ⟨Y, e, f⟩
    exact ⟨cls Y, (cls_eq_iff (X ⊗ Y) (𝟙_ C)).2 e, (cls_eq_iff (Y ⊗ X) (𝟙_ C)).2 f⟩

end OMA.P_mo_379974

open OMA.P_mo_379974 in
theorem OMA.solution : type_of% @OMA.S_mo_379974.main := by
  intro C _ _
  refine ⟨OMA.P_mo_379974.monoidC, rfl, fun A B => rfl, ?_⟩
  intro X
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((isUnit_cls X).1 h), ?_⟩
    intro a b hab
    induction a using Quotient.inductionOn with
    | h A =>
      induction b using Quotient.inductionOn with
      | h B =>
        have e : cls X = cls (CategoryTheory.MonoidalCategory.tensorObj A B) := hab
        rcases h2 A B ((cls_eq_iff _ _).1 e) with h | h
        · exact Or.inl ((isUnit_cls A).2 h)
        · exact Or.inr ((isUnit_cls B).2 h)
  · intro h
    refine ⟨fun hu => h.not_isUnit ((isUnit_cls X).2 hu), ?_⟩
    intro A B e
    have e' : cls X = cls A * cls B := (cls_eq_iff _ _).2 e
    rcases h.isUnit_or_isUnit e' with h' | h'
    · exact Or.inl ((isUnit_cls A).1 h')
    · exact Or.inr ((isUnit_cls B).1 h')
