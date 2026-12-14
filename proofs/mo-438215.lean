import OMAStatements.S_mo_438215
import Mathlib
-- Credit: @pankajarm

namespace OMA.W7Semi
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open OrderDual

abbrev D := ℕᵒᵈ

def tens (X Y : D) : D := toDual (ofDual X + ofDual Y)

theorem dle {X Y : D} (h : ofDual Y ≤ ofDual X) : X ≤ Y := h

def hm {X Y : D} (h : ofDual Y ≤ ofDual X) : X ⟶ Y := homOfLE (dle h)

def iso' {X Y : D} (h : ofDual Y = ofDual X) : X ≅ Y where
  hom := hm h.le
  inv := hm h.ge
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

theorem lem {X Y : D} (f : X ⟶ Y) : ofDual Y ≤ ofDual X := leOfHom f

instance monD : MonoidalCategory D where
  tensorObj := tens
  whiskerLeft X _ _ f := hm (Nat.add_le_add_left (lem f) _)
  whiskerRight f Y := hm (Nat.add_le_add_right (lem f) _)
  tensorHom f g := hm (Nat.add_le_add (lem f) (lem g))
  tensorUnit := toDual 0
  associator X Y Z := iso' (by simp [tens, Nat.add_assoc])
  leftUnitor X := iso' (by simp [tens])
  rightUnitor X := iso' (by simp [tens])
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

def termD : IsTerminal (toDual 0 : D) :=
  IsTerminal.ofUniqueHom (fun X => hm (Nat.zero_le _)) (fun _ _ => Subsingleton.elim _ _)

instance semiD : SemiCartesianMonoidalCategory D where
  isTerminalTensorUnit := termD
  fst X Y := hm (show ofDual X ≤ ofDual X + ofDual Y from Nat.le_add_right _ _)
  snd X Y := hm (show ofDual Y ≤ ofDual X + ofDual Y from Nat.le_add_left _ _)
  fst_def _ _ := Subsingleton.elim _ _
  snd_def _ _ := Subsingleton.elim _ _

instance braidD : BraidedCategory D where
  braiding X Y := iso' (show ofDual Y + ofDual X = ofDual X + ofDual Y from Nat.add_comm _ _)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _

instance symD : SymmetricCategory D where
  symmetry _ _ := Subsingleton.elim _ _

def rad (X : D) : D ⥤ D where
  obj Z := toDual (ofDual Z - ofDual X)
  map f := hm (Nat.sub_le_sub_right (lem f) _)

instance closedD : MonoidalClosed D where
  closed X :=
    { rightAdj := rad X
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Y Z =>
            { toFun := fun f => hm (show ofDual Z - ofDual X ≤ ofDual Y by
                have := lem f
                change ofDual Z ≤ ofDual X + ofDual Y at this
                omega)
              invFun := fun g => hm (show ofDual Z ≤ ofDual X + ofDual Y by
                have := lem g
                change ofDual Z - ofDual X ≤ ofDual Y at this
                omega)
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun _ => Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
          homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ } }

theorem notLim : ¬ Nonempty (IsLimit (BinaryFan.mk (SemiCartesianMonoidalCategory.fst (toDual 1 : D) (toDual 1))
      (SemiCartesianMonoidalCategory.snd (toDual 1 : D) (toDual 1)))) := by
  rintro ⟨h⟩
  have f := h.lift (BinaryFan.mk (𝟙 (toDual 1 : D)) (𝟙 (toDual 1 : D)))
  have := lem f
  change 1 + 1 ≤ 1 at this
  omega

theorem full : ∃ (C : Type) (_ : Category.{0} C) (_ : SemiCartesianMonoidalCategory C)
    (_ : BraidedCategory C) (_ : SymmetricCategory C) (_ : MonoidalClosed C),
    ∃ A B : C, ¬ Nonempty (IsLimit (BinaryFan.mk (SemiCartesianMonoidalCategory.fst A B)
      (SemiCartesianMonoidalCategory.snd A B))) :=
  ⟨D, inferInstance, semiD, braidD, symD, closedD, toDual 1, toDual 1, notLim⟩

end OMA.W7Semi

theorem OMA.solution : type_of% @OMA.S_mo_438215.main := OMA.W7Semi.full
