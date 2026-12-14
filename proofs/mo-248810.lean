import OMAStatements.S_mo_248810

-- Problem: Which Drinfeld centers are balanced monoidal, i.e. have a twist?
-- Upstream: statements/mo-248810.lean (declaration OMA.S_mo_248810.main)
-- Credit: @JohannesDav

open CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace MO248810Proof

/-- 3-object small category `C` with `End(zero) = End(one) = {0}` and `End(two) = ZMod 3`. -/
inductive C : Type
  | zero
  | one
  | two
  deriving DecidableEq

inductive Hom : C → C → Type
  | id0 : Hom .zero .zero
  | id1 : Hom .one .one
  | end2 : ZMod 3 → Hom .two .two
  deriving DecidableEq

def compHom : {x y z : C} → Hom x y → Hom y z → Hom x z
  | .zero, .zero, .zero, .id0, .id0 => .id0
  | .one, .one, .one, .id1, .id1 => .id1
  | .two, .two, .two, .end2 a, .end2 b => .end2 (a + b)

def idHom : (x : C) → Hom x x
  | .zero => .id0
  | .one => .id1
  | .two => .end2 0

instance instSmallCategoryC : SmallCategory C where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp := by
    intro x y f
    cases f with
    | id0 => rfl
    | id1 => rfl
    | end2 a => simp [idHom, compHom]
  comp_id := by
    intro x y f
    cases f with
    | id0 => rfl
    | id1 => rfl
    | end2 a => simp [idHom, compHom]
  assoc := by
    intro w x y z f g h
    cases f <;> cases g <;> cases h <;> simp [compHom, add_assoc]

/-- Tensor product on objects: `zero` is the unit, all other products are `two`. -/
def tObj : C → C → C
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .two
  | .one, .two => .two
  | .two, .one => .two
  | .two, .two => .two

/-- Tensor product on morphisms: `id0` acts as identity, all other pairs map to `end2 0`. -/
def tHom : {x₁ y₁ x₂ y₂ : C} → Hom x₁ y₁ → Hom x₂ y₂ → Hom (tObj x₁ x₂) (tObj y₁ y₂)
  | .zero, .zero, _, _, .id0, g => g
  | .one, .one, .zero, .zero, .id1, .id0 => .id1
  | .two, .two, .zero, .zero, .end2 a, .id0 => .end2 a
  | .one, .one, .one, .one, .id1, .id1 => .end2 0
  | .one, .one, .two, .two, .id1, .end2 _ => .end2 0
  | .two, .two, .one, .one, .end2 _, .id1 => .end2 0
  | .two, .two, .two, .two, .end2 _, .end2 _ => .end2 0

lemma tObj_assoc (x y z : C) : tObj (tObj x y) z = tObj x (tObj y z) := by
  cases x <;> cases y <;> cases z <;> rfl

lemma tObj_zero_left (x : C) : tObj .zero x = x := by
  cases x <;> rfl

lemma tObj_zero_right (x : C) : tObj x .zero = x := by
  cases x <;> rfl

instance instMonoidalCategoryStructC : MonoidalCategoryStruct C where
  tensorObj := tObj
  whiskerLeft x _ _ g := tHom (idHom x) g
  whiskerRight f y := tHom f (idHom y)
  tensorHom f g := tHom f g
  tensorUnit := .zero
  associator x y z := eqToIso (tObj_assoc x y z)
  leftUnitor x := eqToIso (tObj_zero_left x)
  rightUnitor x := eqToIso (tObj_zero_right x)

instance instMonoidalCategoryC : MonoidalCategory C where
  tensorHom_def := by
    intro x₁ y₁ x₂ y₂ f g
    change Hom x₁ y₁ at f; change Hom x₂ y₂ at g
    cases f <;> cases g <;>
      first | rfl | (change Hom.end2 _ = Hom.end2 (0 + _); simp) | (change Hom.end2 _ = Hom.end2 (_ + 0); simp)
  id_tensorHom_id := by
    intro x y
    cases x <;> cases y <;> rfl
  tensorHom_comp_tensorHom := by
    intro x₁ y₁ z₁ x₂ y₂ z₂ f₁ g₁ f₂ g₂
    change Hom x₁ y₁ at f₁; change Hom y₁ z₁ at f₂
    change Hom x₂ y₂ at g₁; change Hom y₂ z₂ at g₂
    cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> rfl
  whiskerLeft_id := by
    intro x y
    cases x <;> cases y <;> rfl
  id_whiskerRight := by
    intro x y
    cases x <;> cases y <;> rfl
  associator_naturality := by
    intro x₁ x₂ x₃ y₁ y₂ y₃ f₁ f₂ f₃
    change Hom x₁ y₁ at f₁; change Hom x₂ y₂ at f₂; change Hom x₃ y₃ at f₃
    cases f₁ <;> cases f₂ <;> cases f₃ <;>
      first | rfl | (change Hom.end2 (_ + 0) = Hom.end2 (0 + _); simp)
  leftUnitor_naturality := by
    intro x y f
    change Hom x y at f
    cases f <;> first | rfl | (change Hom.end2 (_ + 0) = Hom.end2 (0 + _); simp)
  rightUnitor_naturality := by
    intro x y f
    change Hom x y at f
    cases f <;> first | rfl | (change Hom.end2 (_ + 0) = Hom.end2 (0 + _); simp)
  pentagon := by
    intro w x y z
    cases w <;> cases x <;> cases y <;> cases z <;> rfl
  triangle := by
    intro x y
    cases x <;> cases y <;> rfl

/-- The half-braiding on object `C.one` with `β C.one = end2 1` and `β C.two = end2 0`. -/
def hbX : HalfBraiding C.one where
  β y := match y with
    | .zero => Iso.refl C.one
    | .one =>
      { hom := Hom.end2 1
        inv := Hom.end2 2
        hom_inv_id := by change Hom.end2 (1 + 2) = Hom.end2 0; decide
        inv_hom_id := by change Hom.end2 (2 + 1) = Hom.end2 0; decide }
    | .two => Iso.refl C.two
  monoidal := by
    intro y z
    cases y <;> cases z <;> rfl
  naturality := by
    intro y z f
    change Hom y z at f
    cases f <;> rfl

/-- Object `X = (C.one, hbX)` in `Center C`. -/
def X : Center C := ⟨C.one, hbX⟩

/-- `Y = X ⊗ X` in `Center C` (underlying object `C.two`). -/
noncomputable def Y : Center C := X ⊗ X

/-- Isomorphism `Y ⊗ X ≅ Y` in `Center C` whose underlying morphism is `𝟙 C.two = end2 0`. -/
noncomputable def isoYX : Y ⊗ X ≅ Y where
  hom :=
    { f := Hom.end2 0
      comm := by
        intro u
        cases u <;> rfl }
  inv :=
    { f := Hom.end2 0
      comm := by
        intro u
        cases u <;> rfl }
  hom_inv_id := by
    ext
    rfl
  inv_hom_id := by
    ext
    rfl

theorem no_twist :
    ¬ ∃ θ : 𝟭 (Center C) ≅ 𝟭 (Center C), ∀ A B : Center C,
      θ.hom.app (A ⊗ B) = (θ.hom.app A ⊗ₘ θ.hom.app B) ≫
        (β_ A B).hom ≫ (β_ B A).hom := by
  rintro ⟨θ, hθ⟩
  -- From naturality of θ on isoYX : Y ⊗ X ≅ Y, θ(Y ⊗ X).f = θ(Y).f
  have hnat : (isoYX.hom ≫ θ.hom.app Y).f = (θ.hom.app (Y ⊗ X) ≫ isoYX.hom).f :=
    congrArg Center.Hom.f (θ.hom.naturality isoYX.hom)
  have h1 : (θ.hom.app (Y ⊗ X)).f = (θ.hom.app Y).f := by
    have hYf : ∃ a : ZMod 3, (θ.hom.app Y).f = Hom.end2 a := by
      generalize (θ.hom.app Y).f = g
      change Hom C.two C.two at g
      cases g with | end2 a => exact ⟨a, rfl⟩
    have hYXf : ∃ b : ZMod 3, (θ.hom.app (Y ⊗ X)).f = Hom.end2 b := by
      generalize (θ.hom.app (Y ⊗ X)).f = g
      change Hom C.two C.two at g
      cases g with | end2 b => exact ⟨b, rfl⟩
    rcases hYf with ⟨a, ha⟩
    rcases hYXf with ⟨b, hb⟩
    change compHom (Hom.end2 0) (θ.hom.app Y).f = compHom (θ.hom.app (Y ⊗ X)).f (Hom.end2 0) at hnat
    rw [ha, hb] at hnat ⊢
    change Hom.end2 (0 + a) = Hom.end2 (b + 0) at hnat
    simp at hnat
    rw [hnat]
  -- Expand hθ Y X on underlying morphisms:
  have hYX := congrArg Center.Hom.f (hθ Y X)
  have hY0 : (θ.hom.app Y).f = Hom.end2 0 := by
    rw [← h1, hYX]
    have hYf : ∃ a : ZMod 3, (θ.hom.app Y).f = Hom.end2 a := by
      generalize (θ.hom.app Y).f = g
      change Hom C.two C.two at g
      cases g with
      | end2 a => exact ⟨a, rfl⟩
    have hXf : (θ.hom.app X).f = Hom.id1 := by
      generalize (θ.hom.app X).f = g
      change Hom C.one C.one at g
      cases g
      rfl
    rcases hYf with ⟨a, ha⟩
    change tHom (θ.hom.app Y).f (θ.hom.app X).f ≫ (β_ Y X).hom.f ≫ (β_ X Y).hom.f = Hom.end2 0
    rw [ha, hXf]
    rfl
  -- Now expand hθ X X on underlying morphisms:
  have hXX := congrArg Center.Hom.f (hθ X X)
  change (θ.hom.app Y).f = tHom (θ.hom.app X).f (θ.hom.app X).f ≫ (β_ X X).hom.f ≫ (β_ X X).hom.f at hXX
  rw [hY0] at hXX
  have hXf : (θ.hom.app X).f = Hom.id1 := by
    generalize (θ.hom.app X).f = g
    change Hom C.one C.one at g
    cases g
    rfl
  rw [hXf] at hXX
  change Hom.end2 0 = Hom.end2 (0 + (1 + 1)) at hXX
  exact absurd (Hom.end2.inj hXX) (by decide)

end MO248810Proof

theorem OMA.solution : type_of% @OMA.S_mo_248810.main := by
  intro hall
  exact MO248810Proof.no_twist (hall MO248810Proof.C)
