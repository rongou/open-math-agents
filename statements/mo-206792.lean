import Mathlib

/-!
# Can you "combine" Ord and Mon to get Cat?

Source: https://mathoverflow.net/questions/206792
Credit: @marcusbuffett

Categories are monads in the bicategory of spans of sets. A span on the
object set consists of a set of arrows with source and target maps. Its
unit chooses the identities and its multiplication composes pairs in
the pullback of target and source. Recovering the hom sets as fibers
identifies one-object categories with monoids and thin categories with
preorders.
-/

namespace OMA.S_mo_206792

open CategoryTheory
universe u v

/-- Unit and multiplication of a span on a set, expressed on its composable pairs. -/
structure SpanMonad (O A : Type*) where
  src : A → O
  tgt : A → O
  unit : O → A
  mul : (f g : A) → tgt f = src g → A
  src_unit : ∀ x, src (unit x) = x
  tgt_unit : ∀ x, tgt (unit x) = x
  src_mul : ∀ f g h, src (mul f g h) = src f
  tgt_mul : ∀ f g h, tgt (mul f g h) = tgt g
  unit_mul : ∀ f, mul (unit (src f)) f (tgt_unit _) = f
  mul_unit : ∀ f, mul f (unit (tgt f)) (src_unit _).symm = f
  assoc : ∀ f g k (h : tgt f = src g) (j : tgt g = src k),
    mul (mul f g h) k ((tgt_mul _ _ _).trans j) =
      mul f (mul g k j) (h.trans (src_mul _ _ _).symm)

/-- The hom set given by a fiber of the endpoints of the span. -/
def SpanMonad.Hom {O A : Type*} (S : SpanMonad O A) (x y : O) :=
  {f : A // S.src f = x ∧ S.tgt f = y}

/-- The category recovered from a span monad by taking its hom fibers. -/
abbrev SpanMonad.toCategory {O A : Type*} (S : SpanMonad O A) : Category O where
  Hom := S.Hom
  id x := ⟨S.unit x, S.src_unit x, S.tgt_unit x⟩
  comp f g :=
    let h := f.2.2.trans g.2.1.symm
    ⟨S.mul f.1 g.1 h,
      (S.src_mul _ _ h).trans f.2.1, (S.tgt_mul _ _ h).trans g.2.2⟩
  id_comp f := by
    apply Subtype.ext
    rcases f with ⟨f, hsrc, _⟩
    subst_vars
    exact S.unit_mul f
  comp_id f := by
    apply Subtype.ext
    rcases f with ⟨f, _, htgt⟩
    subst_vars
    exact S.mul_unit f
  assoc f g h := by
    apply Subtype.ext
    exact S.assoc f.1 g.1 h.1 (f.2.2.trans g.2.1.symm) (g.2.2.trans h.2.1.symm)

theorem main :
  ∀ {O : Type u} [Category.{v} O],
    ∃ (A : Type (max u v)) (S : SpanMonad O A) (e : ∀ x y : O, (x ⟶ y) ≃ S.Hom x y),
      (∀ x, (e x x (𝟙 x)).1 = S.unit x) ∧
      ∀ (x y z : O) (f : x ⟶ y) (g : y ⟶ z),
        (e x z (f ≫ g)).1 = S.mul (e x y f).1 (e y z g).1
          ((e x y f).2.2.trans (e y z g).2.1.symm) := by
  sorry

end OMA.S_mo_206792
