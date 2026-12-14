import Mathlib.CategoryTheory.Types.Basic

/-!
# Co-Yoneda (density) coend universal property

Source: https://mathoverflow.net/questions/477361 (question body).
In discussing equation (A) from Lemma 3.2 of Rosebrugh and Wood, the question invokes the
co-Yoneda / density formula `∫^h Hom_C(h, a) × F(h) ≅ F(a)` for a functor `F : C → Type`.

Conventions:
* `C` is a small category (`CategoryTheory.SmallCategory C`) and `F : C ⥤ Type` is a
  set-valued functor (`Mathlib.CategoryTheory.Types.Basic`).
* The coend universal property of `F.obj a` with structural maps
  `(v, x) ↦ F.map v x : (h ⟶ a) × F.obj h → F.obj a` is stated directly: every dinatural
  family (cowedge) `β` into a type `X` factors uniquely through `F.obj a`.

Credit: @yhay81

Not stated here: the proarrow equipment setting, codiscrete cofibrations, and the question's
specific query about why the coend in equation (A) is indexed over `L(M, X)` rather than
`N(M, X)`.
-/

namespace OMA.S_mo_477361

open CategoryTheory

theorem main :
    ∀ (C : Type) [SmallCategory C] (F : C ⥤ Type) (a : C) (X : Type)
      (β : ∀ (h : C), (h ⟶ a) × F.obj h → X),
      (∀ (h h' : C) (f : h ⟶ h') (v : h' ⟶ a) (x : F.obj h),
        β h' (v, F.map f x) = β h (f ≫ v, x)) →
      ∃! (u : F.obj a → X), ∀ (h : C) (v : h ⟶ a) (x : F.obj h),
        u (F.map v x) = β h (v, x) := by
  sorry

end OMA.S_mo_477361
