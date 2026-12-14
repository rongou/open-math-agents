import OMAStatements.S_mo_431143

/-!
# Proof of MO-431143

1. In any distributive monoidal category `C`, we construct the explicit alternating-tensor
   coproduct algebra `P` on `altCoprodObj C Abar.carrier Bbar.carrier`, the canonical algebra
   morphisms `inl : AssocAlgHom A P` and `inr : AssocAlgHom B P`, and verify the universal
   property `IsAlgCoproduct A B P inl inr`.
2. In `setDistMonoidalCat`, we take `Abar = Bbar = PUnit` (trivial non-unital multiplication)
   and `A = B = Bool` (with `false` as unit and Boolean `or` as multiplication), instantiate
   Part 1 to obtain `P`, exhibit an injection `Nat → P.carrier` via alternating words of length
   `n`, show `Bool × Bool` admits no injection from `Nat` by explicit 5-point pigeonhole, and
   conclude that no `CatIso` exists between `P.carrier` and `A.carrier × B.carrier`.
-/

namespace OMA.P_mo_431143

open OMA.S_mo_431143

section CatHelpers

variable {C : Cat}

/-- Transport along an equality of objects as a morphism in `C`. -/
def eqToHom {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  h ▸ C.id X

lemma eqToHom_refl (X : C.Obj) : eqToHom (C := C) (rfl : X = X) = C.id X := rfl

lemma eqToHom_trans {X Y Z : C.Obj} (h₁ : X = Y) (h₂ : Y = Z) :
    C.comp (eqToHom h₂) (eqToHom h₁) = eqToHom (h₁.trans h₂) := by
  cases h₁; cases h₂; exact C.id_comp _

lemma eqToHom_inv {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h.symm) (eqToHom h) = C.id X := by
  cases h; exact C.id_comp _

lemma eqToHom_inv' {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h) (eqToHom h.symm) = C.id Y := by
  cases h; exact C.id_comp _

def idIso (X : C.Obj) : CatIso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

lemma iso_cancel_right {X Y Z : C.Obj} (e : CatIso C X Y) (f g : C.Hom Y Z)
    (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  calc
    f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp e.hom e.inv) := by rw [e.inv_hom]
    _ = C.comp (C.comp f e.hom) e.inv := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp g e.hom) e.inv := by rw [h]
    _ = C.comp g (C.comp e.hom e.inv) := C.comp_assoc _ _ _
    _ = C.comp g (C.id Y) := by rw [e.inv_hom]
    _ = g := C.comp_id g

lemma iso_cancel_left {X Y Z : C.Obj} (e : CatIso C Y Z) (f g : C.Hom X Y)
    (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  calc
    f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp e.inv e.hom) f := by rw [e.hom_inv]
    _ = C.comp e.inv (C.comp e.hom f) := C.comp_assoc _ _ _
    _ = C.comp e.inv (C.comp e.hom g) := by rw [h]
    _ = C.comp (C.comp e.inv e.hom) g := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id Y) g := by rw [e.hom_inv]
    _ = g := C.id_comp g

end CatHelpers

section MonoidalHelpers

variable {C : MonoidalCat}

lemma assoc_inv_nat {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) (h : C.Hom Z₁ Z₂) :
    C.comp (C.assoc X₂ Y₂ Z₂).inv (C.tensorHom f (C.tensorHom g h)) =
      C.comp (C.tensorHom (C.tensorHom f g) h) (C.assoc X₁ Y₁ Z₁).inv := by
  apply iso_cancel_left (C.assoc X₂ Y₂ Z₂)
  calc
    C.comp (C.assoc X₂ Y₂ Z₂).hom
        (C.comp (C.assoc X₂ Y₂ Z₂).inv (C.tensorHom f (C.tensorHom g h)))
      = C.comp (C.comp (C.assoc X₂ Y₂ Z₂).hom (C.assoc X₂ Y₂ Z₂).inv)
          (C.tensorHom f (C.tensorHom g h)) := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id _) (C.tensorHom f (C.tensorHom g h)) := by
          rw [(C.assoc X₂ Y₂ Z₂).inv_hom]
    _ = C.tensorHom f (C.tensorHom g h) := C.id_comp _
    _ = C.comp (C.tensorHom f (C.tensorHom g h)) (C.id _) := (C.comp_id _).symm
    _ = C.comp (C.tensorHom f (C.tensorHom g h))
          (C.comp (C.assoc X₁ Y₁ Z₁).hom (C.assoc X₁ Y₁ Z₁).inv) := by
          rw [(C.assoc X₁ Y₁ Z₁).inv_hom]
    _ = C.comp (C.comp (C.tensorHom f (C.tensorHom g h)) (C.assoc X₁ Y₁ Z₁).hom)
          (C.assoc X₁ Y₁ Z₁).inv := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp (C.assoc X₂ Y₂ Z₂).hom (C.tensorHom (C.tensorHom f g) h))
          (C.assoc X₁ Y₁ Z₁).inv := by rw [← C.assoc_nat f g h]
    _ = C.comp (C.assoc X₂ Y₂ Z₂).hom
          (C.comp (C.tensorHom (C.tensorHom f g) h) (C.assoc X₁ Y₁ Z₁).inv) :=
          C.comp_assoc _ _ _

def tensorIso {X₁ Y₁ X₂ Y₂ : C.Obj}
    (e₁ : CatIso C.toCat X₁ Y₁) (e₂ : CatIso C.toCat X₂ Y₂) :
    CatIso C.toCat (C.tensorObj X₁ X₂) (C.tensorObj Y₁ Y₂) where
  hom := C.tensorHom e₁.hom e₂.hom
  inv := C.tensorHom e₁.inv e₂.inv
  hom_inv := by rw [← C.tensor_comp, e₁.hom_inv, e₂.hom_inv, C.tensor_id]
  inv_hom := by rw [← C.tensor_comp, e₁.inv_hom, e₂.inv_hom, C.tensor_id]

lemma eqToHom_tensor_right {X Y₁ Y₂ : C.Obj} (h : Y₁ = Y₂) :
    C.tensorHom (C.id X) (eqToHom (C := C.toCat) h) =
      eqToHom (C := C.toCat) (congrArg (C.tensorObj X) h) := by
  cases h; exact C.tensor_id X Y₁

lemma eqToHom_tensor_left {X₁ X₂ Y : C.Obj} (h : X₁ = X₂) :
    C.tensorHom (eqToHom (C := C.toCat) h) (C.id Y) =
      eqToHom (C := C.toCat) (congrArg (fun Z => C.tensorObj Z Y) h) := by
  cases h; exact C.tensor_id X₁ Y

lemma leftUnitor_tensor (X Y : C.Obj) :
    C.comp (C.leftUnitor (C.tensorObj X Y)).hom (C.assoc C.unit X Y).hom =
      C.tensorHom (C.leftUnitor X).hom (C.id Y) := by
  have h1 :
      C.comp (C.tensorHom (C.id C.unit)
          (C.comp (C.leftUnitor (C.tensorObj X Y)).hom (C.assoc C.unit X Y).hom))
        (C.assoc C.unit (C.tensorObj C.unit X) Y).hom =
      C.comp (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor X).hom (C.id Y)))
        (C.assoc C.unit (C.tensorObj C.unit X) Y).hom := by
    have hL := C.triangle C.unit (C.tensorObj X Y)
    have hR := C.triangle C.unit X
    calc
      C.comp (C.tensorHom (C.id C.unit)
          (C.comp (C.leftUnitor (C.tensorObj X Y)).hom (C.assoc C.unit X Y).hom))
          (C.assoc C.unit (C.tensorObj C.unit X) Y).hom
        = C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y)).hom)
            (C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
              (C.assoc C.unit (C.tensorObj C.unit X) Y).hom) := by
            rw [← C.comp_assoc, ← C.tensor_comp, C.id_comp]
      _ = C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y)).hom)
            (C.comp (C.comp (C.assoc C.unit C.unit (C.tensorObj X Y)).hom
              (C.assoc (C.tensorObj C.unit C.unit) X Y).hom)
              (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y))) := by
            have hp := C.pentagon C.unit C.unit X Y
            have hpinv :
                C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
                  (C.assoc C.unit (C.tensorObj C.unit X) Y).hom =
                C.comp (C.comp (C.assoc C.unit C.unit (C.tensorObj X Y)).hom
                  (C.assoc (C.tensorObj C.unit C.unit) X Y).hom)
                  (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y)) := by
              calc
                C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
                    (C.assoc C.unit (C.tensorObj C.unit X) Y).hom
                  = C.comp (C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
                      (C.assoc C.unit (C.tensorObj C.unit X) Y).hom) (C.id _) := (C.comp_id _).symm
                _ = C.comp (C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
                      (C.assoc C.unit (C.tensorObj C.unit X) Y).hom)
                      (C.comp (C.tensorHom (C.assoc C.unit C.unit X).hom (C.id Y))
                        (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y))) := by
                      rw [← C.tensor_comp, (C.assoc C.unit C.unit X).inv_hom, C.id_comp, C.tensor_id]
                _ = C.comp (C.comp (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y).hom)
                      (C.comp (C.assoc C.unit (C.tensorObj C.unit X) Y).hom
                        (C.tensorHom (C.assoc C.unit C.unit X).hom (C.id Y))))
                      (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y)) := by
                      simp only [C.comp_assoc]
                _ = C.comp (C.comp (C.assoc C.unit C.unit (C.tensorObj X Y)).hom
                      (C.assoc (C.tensorObj C.unit C.unit) X Y).hom)
                      (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y)) := by rw [← hp]
            rw [hpinv]
      _ = C.comp (C.comp (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y)).hom)
            (C.assoc C.unit C.unit (C.tensorObj X Y)).hom)
            (C.comp (C.assoc (C.tensorObj C.unit C.unit) X Y).hom
              (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y))) := by
            simp only [C.comp_assoc]
      _ = C.comp (C.tensorHom (C.rightUnitor C.unit).hom (C.id (C.tensorObj X Y)))
            (C.comp (C.assoc (C.tensorObj C.unit C.unit) X Y).hom
              (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y))) := by rw [hL]
      _ = C.comp (C.comp (C.tensorHom (C.rightUnitor C.unit).hom (C.tensorHom (C.id X) (C.id Y)))
            (C.assoc (C.tensorObj C.unit C.unit) X Y).hom)
            (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y)) := by
            rw [C.tensor_id, C.comp_assoc]
      _ = C.comp (C.comp (C.assoc C.unit X Y).hom
            (C.tensorHom (C.tensorHom (C.rightUnitor C.unit).hom (C.id X)) (C.id Y)))
            (C.tensorHom (C.assoc C.unit C.unit X).inv (C.id Y)) := by
            rw [← C.assoc_nat (C.rightUnitor C.unit).hom (C.id X) (C.id Y)]
      _ = C.comp (C.assoc C.unit X Y).hom
            (C.tensorHom (C.comp (C.tensorHom (C.rightUnitor C.unit).hom (C.id X))
              (C.assoc C.unit C.unit X).inv) (C.id Y)) := by
            rw [C.comp_assoc, ← C.tensor_comp, C.id_comp]
      _ = C.comp (C.assoc C.unit X Y).hom
            (C.tensorHom (C.tensorHom (C.id C.unit) (C.leftUnitor X).hom) (C.id Y)) := by
            have hR' :
                C.comp (C.tensorHom (C.rightUnitor C.unit).hom (C.id X))
                  (C.assoc C.unit C.unit X).inv =
                C.tensorHom (C.id C.unit) (C.leftUnitor X).hom := by
              rw [← hR, C.comp_assoc, (C.assoc C.unit C.unit X).inv_hom, C.comp_id]
            rw [hR']
      _ = C.comp (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor X).hom (C.id Y)))
            (C.assoc C.unit (C.tensorObj C.unit X) Y).hom :=
            C.assoc_nat (C.id C.unit) (C.leftUnitor X).hom (C.id Y)
  have h2 :
      C.tensorHom (C.id C.unit)
        (C.comp (C.leftUnitor (C.tensorObj X Y)).hom (C.assoc C.unit X Y).hom) =
      C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor X).hom (C.id Y)) :=
    iso_cancel_right (C.assoc C.unit (C.tensorObj C.unit X) Y) _ _ h1
  have h3 :
      C.comp (C.comp (C.leftUnitor (C.tensorObj X Y)).hom (C.assoc C.unit X Y).hom)
        (C.leftUnitor (C.tensorObj (C.tensorObj C.unit X) Y)).hom =
      C.comp (C.tensorHom (C.leftUnitor X).hom (C.id Y))
        (C.leftUnitor (C.tensorObj (C.tensorObj C.unit X) Y)).hom := by
    rw [← C.leftUnitor_nat, ← C.leftUnitor_nat, h2]
  exact iso_cancel_right (C.leftUnitor (C.tensorObj (C.tensorObj C.unit X) Y)) _ _ h3

lemma rightUnitor_tensor (X Y : C.Obj) :
    C.comp (C.tensorHom (C.id X) (C.rightUnitor Y).hom) (C.assoc X Y C.unit).hom =
      (C.rightUnitor (C.tensorObj X Y)).hom := by
  have h1 :
      C.comp (C.tensorHom (C.comp (C.tensorHom (C.id X) (C.rightUnitor Y).hom)
          (C.assoc X Y C.unit).hom) (C.id C.unit))
        (C.assoc (C.tensorObj X Y) C.unit C.unit).inv =
      C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id C.unit))
        (C.assoc (C.tensorObj X Y) C.unit C.unit).inv := by
    have hL := C.triangle (C.tensorObj X Y) C.unit
    have hR := C.triangle Y C.unit
    calc
      C.comp (C.tensorHom (C.comp (C.tensorHom (C.id X) (C.rightUnitor Y).hom)
          (C.assoc X Y C.unit).hom) (C.id C.unit))
          (C.assoc (C.tensorObj X Y) C.unit C.unit).inv
        = C.comp (C.tensorHom (C.tensorHom (C.id X) (C.rightUnitor Y).hom) (C.id C.unit))
            (C.comp (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit))
              (C.assoc (C.tensorObj X Y) C.unit C.unit).inv) := by
            rw [← C.comp_assoc, ← C.tensor_comp, C.id_comp]
      _ = C.comp (C.tensorHom (C.tensorHom (C.id X) (C.rightUnitor Y).hom) (C.id C.unit))
            (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).inv
              (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).inv)
                (C.assoc X Y (C.tensorObj C.unit C.unit)).hom)) := by
            have hp := C.pentagon X Y C.unit C.unit
            have hpinv :
                C.comp (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit))
                  (C.assoc (C.tensorObj X Y) C.unit C.unit).inv =
                C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).inv
                  (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).inv)
                    (C.assoc X Y (C.tensorObj C.unit C.unit)).hom) := by
              apply iso_cancel_left (C.assoc X (C.tensorObj Y C.unit) C.unit)
              apply iso_cancel_left (tensorIso (C := C) (idIso X) (C.assoc Y C.unit C.unit))
              apply iso_cancel_right (C.assoc (C.tensorObj X Y) C.unit C.unit)
              dsimp only [tensorIso, idIso]
              calc
                C.comp (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).hom)
                    (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).hom
                      (C.comp (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit))
                        (C.assoc (C.tensorObj X Y) C.unit C.unit).inv)))
                    (C.assoc (C.tensorObj X Y) C.unit C.unit).hom
                  = C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).hom)
                      (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).hom
                        (C.tensorHom (C.assoc X Y C.unit).hom (C.id C.unit))) := by
                      simp only [C.comp_assoc, (C.assoc (C.tensorObj X Y) C.unit C.unit).hom_inv,
                        C.comp_id]
                _ = C.comp (C.assoc X Y (C.tensorObj C.unit C.unit)).hom
                      (C.assoc (C.tensorObj X Y) C.unit C.unit).hom := hp.symm
                _ = C.comp (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).hom)
                      (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).hom
                        (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit).inv
                          (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).inv)
                            (C.assoc X Y (C.tensorObj C.unit C.unit)).hom))))
                      (C.assoc (C.tensorObj X Y) C.unit C.unit).hom := by
                      rw [← C.comp_assoc (C.assoc X (C.tensorObj Y C.unit) C.unit).hom,
                        (C.assoc X (C.tensorObj Y C.unit) C.unit).inv_hom, C.id_comp,
                        ← C.comp_assoc (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).hom),
                        ← C.tensor_comp, C.id_comp, (C.assoc Y C.unit C.unit).inv_hom,
                        C.tensor_id, C.id_comp]
            rw [hpinv]
      _ = C.comp (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.rightUnitor Y).hom) (C.id C.unit))
            (C.assoc X (C.tensorObj Y C.unit) C.unit).inv)
            (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).inv)
              (C.assoc X Y (C.tensorObj C.unit C.unit)).hom) := by
            simp only [C.comp_assoc]
      _ = C.comp (C.comp (C.assoc X Y C.unit).inv
            (C.tensorHom (C.id X) (C.tensorHom (C.rightUnitor Y).hom (C.id C.unit))))
            (C.comp (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit).inv)
              (C.assoc X Y (C.tensorObj C.unit C.unit)).hom) := by
            rw [← assoc_inv_nat (C.id X) (C.rightUnitor Y).hom (C.id C.unit)]
      _ = C.comp (C.assoc X Y C.unit).inv
            (C.comp (C.tensorHom (C.id X)
              (C.comp (C.tensorHom (C.rightUnitor Y).hom (C.id C.unit))
                (C.assoc Y C.unit C.unit).inv))
              (C.assoc X Y (C.tensorObj C.unit C.unit)).hom) := by
            simp only [C.comp_assoc]
            rw [← C.comp_assoc (C.tensorHom (C.id X) _), ← C.tensor_comp, C.id_comp]
      _ = C.comp (C.assoc X Y C.unit).inv
            (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.unit).hom))
              (C.assoc X Y (C.tensorObj C.unit C.unit)).hom) := by
            have hR' :
                C.comp (C.tensorHom (C.rightUnitor Y).hom (C.id C.unit))
                  (C.assoc Y C.unit C.unit).inv =
                C.tensorHom (C.id Y) (C.leftUnitor C.unit).hom := by
              rw [← hR, C.comp_assoc, (C.assoc Y C.unit C.unit).inv_hom, C.comp_id]
            rw [hR']
      _ = C.comp (C.assoc X Y C.unit).inv
            (C.comp (C.assoc X Y C.unit).hom
              (C.tensorHom (C.tensorHom (C.id X) (C.id Y)) (C.leftUnitor C.unit).hom)) := by
            rw [← C.assoc_nat (C.id X) (C.id Y) (C.leftUnitor C.unit).hom]
      _ = C.tensorHom (C.id (C.tensorObj X Y)) (C.leftUnitor C.unit).hom := by
            rw [← C.comp_assoc, (C.assoc X Y C.unit).hom_inv, C.id_comp, C.tensor_id]
      _ = C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id C.unit))
            (C.assoc (C.tensorObj X Y) C.unit C.unit).inv := by
            rw [← hL, C.comp_assoc, (C.assoc (C.tensorObj X Y) C.unit C.unit).inv_hom, C.comp_id]
  have h2 :
      C.tensorHom (C.comp (C.tensorHom (C.id X) (C.rightUnitor Y).hom)
          (C.assoc X Y C.unit).hom) (C.id C.unit) =
      C.tensorHom (C.rightUnitor (C.tensorObj X Y)).hom (C.id C.unit) := by
    have h1' := congrArg (fun f => C.comp f (C.assoc (C.tensorObj X Y) C.unit C.unit).hom) h1
    simpa only [C.comp_assoc, (C.assoc (C.tensorObj X Y) C.unit C.unit).hom_inv, C.comp_id] using h1'
  have h3 :
      C.comp (C.comp (C.tensorHom (C.id X) (C.rightUnitor Y).hom) (C.assoc X Y C.unit).hom)
        (C.rightUnitor (C.tensorObj (C.tensorObj X Y) C.unit)).hom =
      C.comp (C.rightUnitor (C.tensorObj X Y)).hom
        (C.rightUnitor (C.tensorObj (C.tensorObj X Y) C.unit)).hom := by
    rw [← C.rightUnitor_nat, ← C.rightUnitor_nat, h2]
  exact iso_cancel_right (C.rightUnitor (C.tensorObj (C.tensorObj X Y) C.unit)) _ _ h3

end MonoidalHelpers

section DistHelpers

variable {C : DistMonoidalCat}

lemma coprodIn_eqToHom {I : Type 0} (F : I → C.Obj) {i j : I} (h : i = j) :
    C.comp (C.coprodIn F j) (eqToHom (C := C.toCat) (congrArg F h)) = C.coprodIn F i := by
  cases h; exact C.comp_id _

/-- Construct a morphism out of `(∐_i F i) ⊗ (∐_j G j)` from its components `F i ⊗ G j → Z`. -/
def coprodTensorDesc {I J : Type 0} (F : I → C.Obj) (G : J → C.Obj) {Z : C.Obj}
    (g : ∀ (i : I) (j : J), C.Hom (C.tensorObj (F i) (G j)) Z) :
    C.Hom (C.tensorObj (C.coprodObj I F) (C.coprodObj J G)) Z :=
  C.comp
    (C.coprodDesc (fun i =>
      C.comp (C.coprodDesc (fun j => g i j)) (C.distLeft (F i) G).inv))
    (C.distRight F (C.coprodObj J G)).inv

lemma coprodTensorDesc_in {I J : Type 0} (F : I → C.Obj) (G : J → C.Obj) {Z : C.Obj}
    (g : ∀ (i : I) (j : J), C.Hom (C.tensorObj (F i) (G j)) Z) (i : I) (j : J) :
    C.comp (coprodTensorDesc F G g) (C.tensorHom (C.coprodIn F i) (C.coprodIn G j)) = g i j := by
  have h1 :
      C.tensorHom (C.coprodIn F i) (C.coprodIn G j) =
        C.comp (C.tensorHom (C.coprodIn F i) (C.id (C.coprodObj J G)))
          (C.tensorHom (C.id (F i)) (C.coprodIn G j)) := by
    rw [← C.tensor_comp, C.comp_id, C.id_comp]
  rw [h1, ← C.distRight_in F (C.coprodObj J G) i, ← C.distLeft_in (F i) G j]
  unfold coprodTensorDesc
  calc
    C.comp (C.comp (C.coprodDesc (fun i' =>
        C.comp (C.coprodDesc (fun j' => g i' j')) (C.distLeft (F i') G).inv))
        (C.distRight F (C.coprodObj J G)).inv)
      (C.comp (C.comp (C.distRight F (C.coprodObj J G)).hom
        (C.coprodIn (fun k => C.tensorObj (F k) (C.coprodObj J G)) i))
        (C.comp (C.distLeft (F i) G).hom (C.coprodIn (fun k => C.tensorObj (F i) (G k)) j)))
      = C.comp (C.coprodDesc (fun i' =>
          C.comp (C.coprodDesc (fun j' => g i' j')) (C.distLeft (F i') G).inv))
        (C.comp (C.coprodIn (fun k => C.tensorObj (F k) (C.coprodObj J G)) i)
          (C.comp (C.distLeft (F i) G).hom (C.coprodIn (fun k => C.tensorObj (F i) (G k)) j))) := by
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.distRight F (C.coprodObj J G)).inv,
          (C.distRight F (C.coprodObj J G)).hom_inv, C.id_comp]
    _ = C.comp (C.comp (C.coprodDesc (fun i' =>
          C.comp (C.coprodDesc (fun j' => g i' j')) (C.distLeft (F i') G).inv))
          (C.coprodIn (fun k => C.tensorObj (F k) (C.coprodObj J G)) i))
        (C.comp (C.distLeft (F i) G).hom (C.coprodIn (fun k => C.tensorObj (F i) (G k)) j)) := by
        rw [C.comp_assoc]
    _ = C.comp (C.comp (C.coprodDesc (fun j' => g i j')) (C.distLeft (F i) G).inv)
        (C.comp (C.distLeft (F i) G).hom (C.coprodIn (fun k => C.tensorObj (F i) (G k)) j)) := by
        rw [C.coprodDesc_in]
    _ = C.comp (C.coprodDesc (fun j' => g i j'))
        (C.coprodIn (fun k => C.tensorObj (F i) (G k)) j) := by
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.distLeft (F i) G).inv, (C.distLeft (F i) G).hom_inv, C.id_comp]
    _ = g i j := C.coprodDesc_in _ j

lemma coprodTensor_uniq {I J : Type 0} (F : I → C.Obj) (G : J → C.Obj) {Z : C.Obj}
    (h₁ h₂ : C.Hom (C.tensorObj (C.coprodObj I F) (C.coprodObj J G)) Z)
    (heq : ∀ (i : I) (j : J),
      C.comp h₁ (C.tensorHom (C.coprodIn F i) (C.coprodIn G j)) =
      C.comp h₂ (C.tensorHom (C.coprodIn F i) (C.coprodIn G j))) : h₁ = h₂ := by
  apply iso_cancel_right (C.distRight F (C.coprodObj J G))
  apply C.coprodDesc_uniq
  intro i
  rw [C.comp_assoc, C.comp_assoc, C.distRight_in]
  apply iso_cancel_right (C.distLeft (F i) G)
  apply C.coprodDesc_uniq
  intro j
  rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.distLeft_in,
    ← C.tensor_comp, C.comp_id, C.id_comp]
  exact heq i j

lemma coprodTriple_uniq {I J K : Type 0} (F : I → C.Obj) (G : J → C.Obj) (H : K → C.Obj) {Z : C.Obj}
    (h₁ h₂ : C.Hom (C.tensorObj (C.tensorObj (C.coprodObj I F) (C.coprodObj J G))
      (C.coprodObj K H)) Z)
    (heq : ∀ (i : I) (j : J) (k : K),
      C.comp h₁ (C.tensorHom (C.tensorHom (C.coprodIn F i) (C.coprodIn G j)) (C.coprodIn H k)) =
      C.comp h₂ (C.tensorHom (C.tensorHom (C.coprodIn F i) (C.coprodIn G j)) (C.coprodIn H k))) :
    h₁ = h₂ := by
  apply iso_cancel_right (C.distLeft (C.tensorObj (C.coprodObj I F) (C.coprodObj J G)) H)
  apply C.coprodDesc_uniq
  intro k
  rw [C.comp_assoc, C.comp_assoc, C.distLeft_in]
  apply iso_cancel_right (tensorIso (C := C.toMonoidalCat)
    (C.distRight F (C.coprodObj J G)) (idIso (H k)))
  apply iso_cancel_right (C.distRight (fun i => C.tensorObj (F i) (C.coprodObj J G)) (H k))
  apply C.coprodDesc_uniq
  intro i
  dsimp only [tensorIso, idIso]
  rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.distRight_in,
    ← C.tensor_comp, C.distRight_in, C.id_comp]
  apply iso_cancel_right (tensorIso (C := C.toMonoidalCat)
    (C.distLeft (F i) G) (idIso (H k)))
  apply iso_cancel_right (C.distRight (fun j => C.tensorObj (F i) (G j)) (H k))
  apply C.coprodDesc_uniq
  intro j
  dsimp only [tensorIso, idIso]
  simp only [C.comp_assoc, C.distRight_in, C.distLeft_in, ← C.tensor_comp, C.id_comp, C.comp_id]
  exact heq i j k

end DistHelpers

section AltWordOps

/-- Multiplication of alternating words: merges boundary letters if they are equal. -/
def mulWordList : List Bool → List Bool → List Bool
  | [], w₂ => w₂
  | [a], [] => [a]
  | [false], false :: r => false :: r
  | [true], true :: r => true :: r
  | [false], true :: r => false :: true :: r
  | [true], false :: r => true :: false :: r
  | a :: b :: r, w₂ => a :: mulWordList (b :: r) w₂

lemma mulWordList_head (b : Bool) (r w₂ : List Bool) :
    ∃ r', mulWordList (b :: r) w₂ = b :: r' := by
  cases r with
  | nil =>
    cases b <;> cases w₂ with
    | nil => exact ⟨[], rfl⟩
    | cons c s => cases c <;> exact ⟨_, rfl⟩
  | cons c r' => exact ⟨mulWordList (c :: r') w₂, rfl⟩

lemma mulWordList_ne_nil (b : Bool) (r w₂ : List Bool) :
    mulWordList (b :: r) w₂ ≠ [] := by
  rcases mulWordList_head b r w₂ with ⟨r', hr'⟩
  rw [hr']
  intro h
  cases h

lemma mulWordList_nil_right (w : List Bool) : mulWordList w [] = w := by
  match w with
  | [] => rfl
  | [_] => rfl
  | a :: b :: r =>
    show a :: mulWordList (b :: r) [] = a :: b :: r
    rw [mulWordList_nil_right (b :: r)]

lemma mulWordList_single_cons_eq (a : Bool) (r : List Bool) :
    mulWordList [a] (a :: r) = a :: r := by
  cases a <;> rfl

lemma mulWordList_single_cons_ne (a b : Bool) (hab : a ≠ b) (r : List Bool) :
    mulWordList [a] (b :: r) = a :: b :: r := by
  cases a <;> cases b <;> first | exact absurd rfl hab | rfl

lemma mulWordList_cons_of_ne_nil (a : Bool) {w : List Bool} (hw : w ≠ []) (w₂ : List Bool) :
    mulWordList (a :: w) w₂ = a :: mulWordList w w₂ := by
  cases w with
  | nil => exact absurd rfl hw
  | cons _ _ => rfl

lemma mulWordList_isAlt {w₁ w₂ : List Bool} (h₁ : IsAlt w₁) (h₂ : IsAlt w₂) :
    IsAlt (mulWordList w₁ w₂) := by
  match w₁ with
  | [] => exact h₂
  | [a] =>
    cases w₂ with
    | nil => trivial
    | cons b r =>
      cases a <;> cases b
      · exact h₂
      · exact ⟨by decide, h₂⟩
      · exact ⟨by decide, h₂⟩
      · exact h₂
  | a :: b :: r =>
    have hab : a ≠ b := h₁.1
    have hbr : IsAlt (b :: r) := h₁.2
    have ih : IsAlt (mulWordList (b :: r) w₂) := mulWordList_isAlt hbr h₂
    rcases mulWordList_head b r w₂ with ⟨r', hr'⟩
    show IsAlt (a :: mulWordList (b :: r) w₂)
    rw [hr'] at ih ⊢
    exact ⟨hab, ih⟩

/-- Multiplication on `AltWord`. -/
def mulWord (w₁ w₂ : AltWord) : AltWord :=
  ⟨mulWordList w₁.1 w₂.1, mulWordList_isAlt w₁.2 w₂.2⟩

lemma mulWordList_assoc (w₁ w₂ w₃ : List Bool) :
    mulWordList (mulWordList w₁ w₂) w₃ = mulWordList w₁ (mulWordList w₂ w₃) := by
  match w₁ with
  | [] => rfl
  | [a] =>
    cases w₂ with
    | nil => rfl
    | cons b r₂ =>
      rcases mulWordList_head b r₂ w₃ with ⟨r', hr'⟩
      cases a <;> cases b
      · change mulWordList (false :: r₂) w₃ = mulWordList [false] (mulWordList (false :: r₂) w₃)
        rw [hr', mulWordList_single_cons_eq]
      · change false :: mulWordList (true :: r₂) w₃ =
          mulWordList [false] (mulWordList (true :: r₂) w₃)
        rw [hr', mulWordList_single_cons_ne false true (by decide)]
      · change true :: mulWordList (false :: r₂) w₃ =
          mulWordList [true] (mulWordList (false :: r₂) w₃)
        rw [hr', mulWordList_single_cons_ne true false (by decide)]
      · change mulWordList (true :: r₂) w₃ = mulWordList [true] (mulWordList (true :: r₂) w₃)
        rw [hr', mulWordList_single_cons_eq]
  | a :: b :: r₁ =>
    rcases mulWordList_head b r₁ w₂ with ⟨r', hr'⟩
    have ih := mulWordList_assoc (b :: r₁) w₂ w₃
    show mulWordList (a :: mulWordList (b :: r₁) w₂) w₃ =
      a :: mulWordList (b :: r₁) (mulWordList w₂ w₃)
    rw [hr'] at ih ⊢
    exact congrArg (List.cons a) ih

end AltWordOps

section AltCoprodAlg

variable {C : DistMonoidalCat}
variable (Abar Bbar : NonUnitalAlg C.toMonoidalCat)

/-- Letter object: `false ↦ Abar.carrier`, `true ↦ Bbar.carrier`. -/
abbrev letterObj (b : Bool) : C.Obj :=
  if b then Bbar.carrier else Abar.carrier

/-- Letter multiplication: `false ↦ Abar.mul`, `true ↦ Bbar.mul`. -/
def letterMul (b : Bool) :
    C.Hom (C.tensorObj (letterObj Abar Bbar b) (letterObj Abar Bbar b)) (letterObj Abar Bbar b) :=
  match b with
  | false => Abar.mul
  | true => Bbar.mul

abbrev T (w : List Bool) : C.Obj :=
  altTensorObj (C := C.toMonoidalCat) Abar.carrier Bbar.carrier w

lemma T_cons_of_ne_nil (a : Bool) {w : List Bool} (hw : w ≠ []) :
    T Abar Bbar (a :: w) = C.tensorObj (letterObj Abar Bbar a) (T Abar Bbar w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons _ _ => rfl

/-- Explicit multiplication morphism `T(w₁) ⊗ T(w₂) → T(mulWordList w₁ w₂)`. -/
def mulMorph : ∀ (w₁ w₂ : List Bool),
    C.Hom (C.tensorObj (T Abar Bbar w₁) (T Abar Bbar w₂)) (T Abar Bbar (mulWordList w₁ w₂))
  | [], w₂ => (C.leftUnitor (T Abar Bbar w₂)).hom
  | [a], [] => (C.rightUnitor (letterObj Abar Bbar a)).hom
  | [false], [false] => Abar.mul
  | [true], [true] => Bbar.mul
  | [false], [true] => C.id (C.tensorObj Abar.carrier Bbar.carrier)
  | [true], [false] => C.id (C.tensorObj Bbar.carrier Abar.carrier)
  | [false], false :: c :: r =>
      C.comp (C.tensorHom Abar.mul (C.id (T Abar Bbar (c :: r))))
        (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r))).inv
  | [true], true :: c :: r =>
      C.comp (C.tensorHom Bbar.mul (C.id (T Abar Bbar (c :: r))))
        (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r))).inv
  | [false], true :: c :: r =>
      C.id (C.tensorObj Abar.carrier (T Abar Bbar (true :: c :: r)))
  | [true], false :: c :: r =>
      C.id (C.tensorObj Bbar.carrier (T Abar Bbar (false :: c :: r)))
  | a :: b :: r, w₂ =>
      C.comp
        (eqToHom (C := C.toCat)
          (T_cons_of_ne_nil Abar Bbar a (mulWordList_ne_nil b r w₂)).symm)
        (C.comp
          (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph (b :: r) w₂))
          (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar w₂)).hom)

lemma mulMorph_single_cons_eq_ne_nil (a : Bool) {w : List Bool} (hw : w ≠ []) :
    mulMorph Abar Bbar [a] (a :: w) =
      C.comp (eqToHom (C := C.toCat) (by
          rw [mulWordList_single_cons_eq, T_cons_of_ne_nil Abar Bbar a hw]))
        (C.comp (C.tensorHom (letterMul Abar Bbar a) (C.id (T Abar Bbar w)))
          (C.comp (C.assoc (letterObj Abar Bbar a) (letterObj Abar Bbar a) (T Abar Bbar w)).inv
            (C.tensorHom (C.id (letterObj Abar Bbar a))
              (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hw))))) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c s =>
    cases a <;>
    · change C.comp (C.tensorHom _ (C.id (T Abar Bbar (c :: s))))
          (C.assoc _ _ (T Abar Bbar (c :: s))).inv =
        C.comp (C.id _) (C.comp (C.tensorHom _ (C.id (T Abar Bbar (c :: s))))
          (C.comp (C.assoc _ _ (T Abar Bbar (c :: s))).inv
            (C.tensorHom (C.id _) (C.id _))))
      rw [C.id_comp, C.tensor_id, C.comp_id]; rfl

lemma mulMorph_single_cons_ne (a b : Bool) (hab : a ≠ b) (r : List Bool) :
    mulMorph Abar Bbar [a] (b :: r) =
      eqToHom (C := C.toCat) (by
        rw [mulWordList_single_cons_ne a b hab r]; rfl) := by
  cases a <;> cases b
  · exact absurd rfl hab
  · cases r <;> rfl
  · cases r <;> rfl
  · exact absurd rfl hab

lemma mulMorph_single_ne_of_head (a b : Bool) (hab : a ≠ b) (w : List Bool) (h : ∃ s, w = b :: s) :
    mulMorph Abar Bbar [a] w =
      eqToHom (C := C.toCat) (by
        rcases h with ⟨s, rfl⟩
        rw [mulWordList_single_cons_ne a b hab s]; rfl) := by
  rcases h with ⟨s, rfl⟩
  exact mulMorph_single_cons_ne Abar Bbar a b hab s

lemma mulMorph_cons_of_ne_nil (a : Bool) {w : List Bool} (hw : w ≠ []) (w₂ : List Bool)
    (hw' : mulWordList w w₂ ≠ []) :
    mulMorph Abar Bbar (a :: w) w₂ =
      C.comp (eqToHom (C := C.toCat) (by
          rw [mulWordList_cons_of_ne_nil a hw w₂, T_cons_of_ne_nil Abar Bbar a hw']))
        (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar w w₂))
          (C.comp (C.assoc (letterObj Abar Bbar a) (T Abar Bbar w) (T Abar Bbar w₂)).hom
            (C.tensorHom (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hw))
              (C.id (T Abar Bbar w₂))))) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b r =>
    change C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a (mulWordList_ne_nil b r w₂)).symm)
        (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (b :: r) w₂))
          (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar w₂)).hom) =
      C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hw').symm)
        (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (b :: r) w₂))
          (C.comp (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar w₂)).hom
            (C.tensorHom (C.id _) (C.id (T Abar Bbar w₂)))))
    rw [C.tensor_id, C.comp_id]

lemma mulMorph_nil_right (w : List Bool) :
    C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right w)))
      (mulMorph Abar Bbar w []) =
    (C.rightUnitor (T Abar Bbar w)).hom := by
  match w with
  | [] =>
    change C.comp (C.id C.unit) (C.leftUnitor C.unit).hom = (C.rightUnitor C.unit).hom
    rw [C.id_comp]
    have h1 := C.triangle C.unit C.unit
    have hR := rightUnitor_tensor (C := C.toMonoidalCat) C.unit C.unit
    have hrr :
        C.tensorHom (C.rightUnitor C.unit).hom (C.id C.unit) =
        (C.rightUnitor (C.tensorObj C.unit C.unit)).hom := by
      apply iso_cancel_left (C.rightUnitor C.unit)
      exact C.rightUnitor_nat (C.rightUnitor C.unit).hom
    have h3 :
        C.tensorHom (C.id C.unit) (C.leftUnitor C.unit).hom =
        C.tensorHom (C.id C.unit) (C.rightUnitor C.unit).hom := by
      apply iso_cancel_right (C.assoc C.unit C.unit C.unit)
      rw [h1, hR, hrr]
    apply iso_cancel_right (C.leftUnitor (C.tensorObj C.unit C.unit))
    rw [← C.leftUnitor_nat, ← C.leftUnitor_nat, h3]
  | [a] =>
    exact C.id_comp _
  | a :: b :: r =>
    have ih := mulMorph_nil_right (b :: r)
    have hne : mulWordList (b :: r) [] ≠ [] := mulWordList_ne_nil b r []
    have heq :
        C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right (a :: b :: r))))
          (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne).symm) =
        C.tensorHom (C.id (letterObj Abar Bbar a))
          (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right (b :: r)))) := by
      change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar)
          (congrArg (List.cons a) (mulWordList_nil_right (b :: r)))))
          (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne).symm) =
        C.tensorHom (C.id (letterObj Abar Bbar a))
          (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right (b :: r))))
      rw [eqToHom_trans, eqToHom_tensor_right]; rfl
    have hcomp :
        C.comp (C.tensorHom (C.id (letterObj Abar Bbar a))
            (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right (b :: r)))))
          (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (b :: r) []))
            (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar [])).hom) =
        C.comp (C.tensorHom (C.id (letterObj Abar Bbar a))
            (C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right (b :: r))))
              (mulMorph Abar Bbar (b :: r) [])))
          (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar [])).hom := by
      rw [← C.comp_assoc, ← C.tensor_comp, C.id_comp]
    change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right (a :: b :: r))))
        (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne).symm)
          (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (b :: r) []))
            (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar [])).hom)) =
      (C.rightUnitor (C.tensorObj (letterObj Abar Bbar a) (T Abar Bbar (b :: r)))).hom
    rw [← C.comp_assoc, heq]
    change C.comp (C.tensorHom (C.id (letterObj Abar Bbar a))
            (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right (b :: r)))))
          (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (b :: r) []))
            (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar [])).hom) =
      (C.rightUnitor (C.tensorObj (letterObj Abar Bbar a) (T Abar Bbar (b :: r)))).hom
    rw [hcomp, ih]
    exact rightUnitor_tensor (C := C.toMonoidalCat) (letterObj Abar Bbar a) (T Abar Bbar (b :: r))

/-- Associativity helper for `w₁ = [a]` and `w₂ = a :: r`. -/
lemma mulMorph_single_cons_eq_aux (a : Bool) (r : List Bool) (w₃ : List Bool) :
    C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc [a] (a :: r) w₃)))
      (C.comp (mulMorph Abar Bbar (mulWordList [a] (a :: r)) w₃)
        (C.tensorHom (mulMorph Abar Bbar [a] (a :: r)) (C.id (T Abar Bbar w₃)))) =
    C.comp (mulMorph Abar Bbar [a] (mulWordList (a :: r) w₃))
      (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (a :: r) w₃))
        (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (a :: r)) (T Abar Bbar w₃)).hom) := by
  cases r with
  | nil =>
    cases w₃ with
    | nil =>
      cases a
      · change C.comp (C.id Abar.carrier) (C.comp (C.rightUnitor Abar.carrier).hom
            (C.tensorHom Abar.mul (C.id C.unit))) =
          C.comp Abar.mul (C.comp (C.tensorHom (C.id Abar.carrier) (C.rightUnitor Abar.carrier).hom)
            (C.assoc Abar.carrier Abar.carrier C.unit).hom)
        rw [C.id_comp, C.rightUnitor_nat, rightUnitor_tensor]
      · change C.comp (C.id Bbar.carrier) (C.comp (C.rightUnitor Bbar.carrier).hom
            (C.tensorHom Bbar.mul (C.id C.unit))) =
          C.comp Bbar.mul (C.comp (C.tensorHom (C.id Bbar.carrier) (C.rightUnitor Bbar.carrier).hom)
            (C.assoc Bbar.carrier Bbar.carrier C.unit).hom)
        rw [C.id_comp, C.rightUnitor_nat, rightUnitor_tensor]
    | cons d s =>
      cases s with
      | nil =>
        cases a <;> cases d
        · change C.comp (C.id _) (C.comp Abar.mul (C.tensorHom Abar.mul (C.id Abar.carrier))) =
            C.comp Abar.mul (C.comp (C.tensorHom (C.id Abar.carrier) Abar.mul)
              (C.assoc Abar.carrier Abar.carrier Abar.carrier).hom)
          rw [C.id_comp]
          exact Abar.mul_assoc
        · change C.comp (C.id _) (C.comp (C.id _) (C.tensorHom Abar.mul (C.id Bbar.carrier))) =
            C.comp (C.comp (C.tensorHom Abar.mul (C.id Bbar.carrier))
              (C.assoc Abar.carrier Abar.carrier Bbar.carrier).inv)
              (C.comp (C.tensorHom (C.id Abar.carrier) (C.id _))
                (C.assoc Abar.carrier Abar.carrier Bbar.carrier).hom)
          rw [C.id_comp, C.id_comp, C.tensor_id, C.id_comp, C.comp_assoc,
            (C.assoc Abar.carrier Abar.carrier Bbar.carrier).hom_inv, C.comp_id]
        · change C.comp (C.id _) (C.comp (C.id _) (C.tensorHom Bbar.mul (C.id Abar.carrier))) =
            C.comp (C.comp (C.tensorHom Bbar.mul (C.id Abar.carrier))
              (C.assoc Bbar.carrier Bbar.carrier Abar.carrier).inv)
              (C.comp (C.tensorHom (C.id Bbar.carrier) (C.id _))
                (C.assoc Bbar.carrier Bbar.carrier Abar.carrier).hom)
          rw [C.id_comp, C.id_comp, C.tensor_id, C.id_comp, C.comp_assoc,
            (C.assoc Bbar.carrier Bbar.carrier Abar.carrier).hom_inv, C.comp_id]
        · change C.comp (C.id _) (C.comp Bbar.mul (C.tensorHom Bbar.mul (C.id Bbar.carrier))) =
            C.comp Bbar.mul (C.comp (C.tensorHom (C.id Bbar.carrier) Bbar.mul)
              (C.assoc Bbar.carrier Bbar.carrier Bbar.carrier).hom)
          rw [C.id_comp]
          exact Bbar.mul_assoc
      | cons e s' =>
        cases a <;> cases d
        · let hZ := T Abar Bbar (e :: s')
          change C.comp (C.id _)
              (C.comp (C.comp (C.tensorHom Abar.mul (C.id hZ))
                (C.assoc Abar.carrier Abar.carrier hZ).inv)
                (C.tensorHom Abar.mul (C.id (C.tensorObj Abar.carrier hZ)))) =
            C.comp (C.comp (C.tensorHom Abar.mul (C.id hZ))
              (C.assoc Abar.carrier Abar.carrier hZ).inv)
              (C.comp (C.tensorHom (C.id Abar.carrier)
                (C.comp (C.tensorHom Abar.mul (C.id hZ))
                  (C.assoc Abar.carrier Abar.carrier hZ).inv))
                (C.assoc Abar.carrier Abar.carrier (C.tensorObj Abar.carrier hZ)).hom)
          rw [C.id_comp]
          apply iso_cancel_right (C.assoc (C.tensorObj Abar.carrier Abar.carrier) Abar.carrier hZ)
          calc
            C.comp (C.comp (C.comp (C.tensorHom Abar.mul (C.id hZ))
                (C.assoc Abar.carrier Abar.carrier hZ).inv)
                (C.tensorHom Abar.mul (C.id (C.tensorObj Abar.carrier hZ))))
                (C.assoc (C.tensorObj Abar.carrier Abar.carrier) Abar.carrier hZ).hom
              = C.comp (C.tensorHom Abar.mul (C.id hZ))
                  (C.comp (C.assoc Abar.carrier Abar.carrier hZ).inv
                    (C.comp (C.tensorHom Abar.mul (C.tensorHom (C.id Abar.carrier) (C.id hZ)))
                      (C.assoc (C.tensorObj Abar.carrier Abar.carrier) Abar.carrier hZ).hom)) := by
                  rw [C.tensor_id]; simp only [C.comp_assoc]
            _ = C.comp (C.tensorHom Abar.mul (C.id hZ))
                  (C.comp (C.assoc Abar.carrier Abar.carrier hZ).inv
                    (C.comp (C.assoc Abar.carrier Abar.carrier hZ).hom
                      (C.tensorHom (C.tensorHom Abar.mul (C.id Abar.carrier)) (C.id hZ)))) := by
                  rw [← C.assoc_nat Abar.mul (C.id Abar.carrier) (C.id hZ)]
            _ = C.tensorHom (C.comp Abar.mul (C.tensorHom Abar.mul (C.id Abar.carrier))) (C.id hZ) := by
                  rw [← C.comp_assoc (C.assoc Abar.carrier Abar.carrier hZ).inv,
                    (C.assoc Abar.carrier Abar.carrier hZ).hom_inv, C.id_comp,
                    ← C.tensor_comp, C.id_comp]
            _ = C.tensorHom (C.comp Abar.mul
                  (C.comp (C.tensorHom (C.id Abar.carrier) Abar.mul)
                    (C.assoc Abar.carrier Abar.carrier Abar.carrier).hom)) (C.id hZ) := by
                  rw [Abar.mul_assoc]
            _ = C.comp (C.tensorHom Abar.mul (C.id hZ))
                  (C.comp (C.tensorHom (C.tensorHom (C.id Abar.carrier) Abar.mul) (C.id hZ))
                    (C.tensorHom (C.assoc Abar.carrier Abar.carrier Abar.carrier).hom (C.id hZ))) := by
                  rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
            _ = C.comp (C.tensorHom Abar.mul (C.id hZ))
                  (C.comp (C.assoc Abar.carrier Abar.carrier hZ).inv
                    (C.comp (C.tensorHom (C.id Abar.carrier) (C.tensorHom Abar.mul (C.id hZ)))
                      (C.comp (C.assoc Abar.carrier (C.tensorObj Abar.carrier Abar.carrier) hZ).hom
                        (C.tensorHom (C.assoc Abar.carrier Abar.carrier Abar.carrier).hom (C.id hZ))))) := by
                  have hnat := assoc_inv_nat (C := C.toMonoidalCat) (C.id Abar.carrier) Abar.mul (C.id hZ)
                  rw [← C.comp_assoc (C.assoc Abar.carrier Abar.carrier hZ).inv, hnat]
                  simp only [C.comp_assoc]
                  rw [← C.comp_assoc (C.assoc Abar.carrier (C.tensorObj Abar.carrier Abar.carrier) hZ).inv,
                    (C.assoc Abar.carrier (C.tensorObj Abar.carrier Abar.carrier) hZ).hom_inv, C.id_comp]
            _ = C.comp (C.tensorHom Abar.mul (C.id hZ))
                  (C.comp (C.assoc Abar.carrier Abar.carrier hZ).inv
                    (C.comp (C.tensorHom (C.id Abar.carrier) (C.tensorHom Abar.mul (C.id hZ)))
                      (C.comp (C.tensorHom (C.id Abar.carrier) (C.assoc Abar.carrier Abar.carrier hZ).inv)
                        (C.comp (C.assoc Abar.carrier Abar.carrier (C.tensorObj Abar.carrier hZ)).hom
                          (C.assoc (C.tensorObj Abar.carrier Abar.carrier) Abar.carrier hZ).hom)))) := by
                  have hp := C.pentagon Abar.carrier Abar.carrier Abar.carrier hZ
                  rw [hp, ← C.comp_assoc (C.tensorHom (C.id Abar.carrier) (C.assoc Abar.carrier Abar.carrier hZ).inv),
                    ← C.tensor_comp, C.id_comp, (C.assoc Abar.carrier Abar.carrier hZ).hom_inv,
                    C.tensor_id, C.id_comp]
            _ = C.comp (C.comp (C.comp (C.tensorHom Abar.mul (C.id hZ))
                  (C.assoc Abar.carrier Abar.carrier hZ).inv)
                  (C.comp (C.tensorHom (C.id Abar.carrier)
                    (C.comp (C.tensorHom Abar.mul (C.id hZ))
                      (C.assoc Abar.carrier Abar.carrier hZ).inv))
                    (C.assoc Abar.carrier Abar.carrier (C.tensorObj Abar.carrier hZ)).hom))
                  (C.assoc (C.tensorObj Abar.carrier Abar.carrier) Abar.carrier hZ).hom := by
                  simp only [C.comp_assoc]
                  rw [← C.comp_assoc (C.tensorHom (C.id Abar.carrier) (C.tensorHom Abar.mul (C.id hZ))),
                    ← C.tensor_comp, C.id_comp]
        · change C.comp (C.id _) (C.comp (C.id _) (C.tensorHom Abar.mul (C.id _))) =
            C.comp (C.comp (C.tensorHom Abar.mul (C.id _))
              (C.assoc Abar.carrier Abar.carrier _).inv)
              (C.comp (C.tensorHom (C.id Abar.carrier) (C.id _))
                (C.assoc Abar.carrier Abar.carrier _).hom)
          rw [C.id_comp, C.id_comp, C.tensor_id, C.id_comp, C.comp_assoc,
            (C.assoc Abar.carrier Abar.carrier _).hom_inv, C.comp_id]
        · change C.comp (C.id _) (C.comp (C.id _) (C.tensorHom Bbar.mul (C.id _))) =
            C.comp (C.comp (C.tensorHom Bbar.mul (C.id _))
              (C.assoc Bbar.carrier Bbar.carrier _).inv)
              (C.comp (C.tensorHom (C.id Bbar.carrier) (C.id _))
                (C.assoc Bbar.carrier Bbar.carrier _).hom)
          rw [C.id_comp, C.id_comp, C.tensor_id, C.id_comp, C.comp_assoc,
            (C.assoc Bbar.carrier Bbar.carrier _).hom_inv, C.comp_id]
        · let hZ := T Abar Bbar (e :: s')
          change C.comp (C.id _)
              (C.comp (C.comp (C.tensorHom Bbar.mul (C.id hZ))
                (C.assoc Bbar.carrier Bbar.carrier hZ).inv)
                (C.tensorHom Bbar.mul (C.id (C.tensorObj Bbar.carrier hZ)))) =
            C.comp (C.comp (C.tensorHom Bbar.mul (C.id hZ))
              (C.assoc Bbar.carrier Bbar.carrier hZ).inv)
              (C.comp (C.tensorHom (C.id Bbar.carrier)
                (C.comp (C.tensorHom Bbar.mul (C.id hZ))
                  (C.assoc Bbar.carrier Bbar.carrier hZ).inv))
                (C.assoc Bbar.carrier Bbar.carrier (C.tensorObj Bbar.carrier hZ)).hom)
          rw [C.id_comp]
          apply iso_cancel_right (C.assoc (C.tensorObj Bbar.carrier Bbar.carrier) Bbar.carrier hZ)
          calc
            C.comp (C.comp (C.comp (C.tensorHom Bbar.mul (C.id hZ))
                (C.assoc Bbar.carrier Bbar.carrier hZ).inv)
                (C.tensorHom Bbar.mul (C.id (C.tensorObj Bbar.carrier hZ))))
                (C.assoc (C.tensorObj Bbar.carrier Bbar.carrier) Bbar.carrier hZ).hom
              = C.comp (C.tensorHom Bbar.mul (C.id hZ))
                  (C.comp (C.assoc Bbar.carrier Bbar.carrier hZ).inv
                    (C.comp (C.tensorHom Bbar.mul (C.tensorHom (C.id Bbar.carrier) (C.id hZ)))
                      (C.assoc (C.tensorObj Bbar.carrier Bbar.carrier) Bbar.carrier hZ).hom)) := by
                  rw [C.tensor_id]; simp only [C.comp_assoc]
            _ = C.comp (C.tensorHom Bbar.mul (C.id hZ))
                  (C.comp (C.assoc Bbar.carrier Bbar.carrier hZ).inv
                    (C.comp (C.assoc Bbar.carrier Bbar.carrier hZ).hom
                      (C.tensorHom (C.tensorHom Bbar.mul (C.id Bbar.carrier)) (C.id hZ)))) := by
                  rw [← C.assoc_nat Bbar.mul (C.id Bbar.carrier) (C.id hZ)]
            _ = C.tensorHom (C.comp Bbar.mul (C.tensorHom Bbar.mul (C.id Bbar.carrier))) (C.id hZ) := by
                  rw [← C.comp_assoc (C.assoc Bbar.carrier Bbar.carrier hZ).inv,
                    (C.assoc Bbar.carrier Bbar.carrier hZ).hom_inv, C.id_comp,
                    ← C.tensor_comp, C.id_comp]
            _ = C.tensorHom (C.comp Bbar.mul
                  (C.comp (C.tensorHom (C.id Bbar.carrier) Bbar.mul)
                    (C.assoc Bbar.carrier Bbar.carrier Bbar.carrier).hom)) (C.id hZ) := by
                  rw [Bbar.mul_assoc]
            _ = C.comp (C.tensorHom Bbar.mul (C.id hZ))
                  (C.comp (C.tensorHom (C.tensorHom (C.id Bbar.carrier) Bbar.mul) (C.id hZ))
                    (C.tensorHom (C.assoc Bbar.carrier Bbar.carrier Bbar.carrier).hom (C.id hZ))) := by
                  rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
            _ = C.comp (C.tensorHom Bbar.mul (C.id hZ))
                  (C.comp (C.assoc Bbar.carrier Bbar.carrier hZ).inv
                    (C.comp (C.tensorHom (C.id Bbar.carrier) (C.tensorHom Bbar.mul (C.id hZ)))
                      (C.comp (C.assoc Bbar.carrier (C.tensorObj Bbar.carrier Bbar.carrier) hZ).hom
                        (C.tensorHom (C.assoc Bbar.carrier Bbar.carrier Bbar.carrier).hom (C.id hZ))))) := by
                  have hnat := assoc_inv_nat (C := C.toMonoidalCat) (C.id Bbar.carrier) Bbar.mul (C.id hZ)
                  rw [← C.comp_assoc (C.assoc Bbar.carrier Bbar.carrier hZ).inv, hnat]
                  simp only [C.comp_assoc]
                  rw [← C.comp_assoc (C.assoc Bbar.carrier (C.tensorObj Bbar.carrier Bbar.carrier) hZ).inv,
                    (C.assoc Bbar.carrier (C.tensorObj Bbar.carrier Bbar.carrier) hZ).hom_inv, C.id_comp]
            _ = C.comp (C.tensorHom Bbar.mul (C.id hZ))
                  (C.comp (C.assoc Bbar.carrier Bbar.carrier hZ).inv
                    (C.comp (C.tensorHom (C.id Bbar.carrier) (C.tensorHom Bbar.mul (C.id hZ)))
                      (C.comp (C.tensorHom (C.id Bbar.carrier) (C.assoc Bbar.carrier Bbar.carrier hZ).inv)
                        (C.comp (C.assoc Bbar.carrier Bbar.carrier (C.tensorObj Bbar.carrier hZ)).hom
                          (C.assoc (C.tensorObj Bbar.carrier Bbar.carrier) Bbar.carrier hZ).hom)))) := by
                  have hp := C.pentagon Bbar.carrier Bbar.carrier Bbar.carrier hZ
                  rw [hp, ← C.comp_assoc (C.tensorHom (C.id Bbar.carrier) (C.assoc Bbar.carrier Bbar.carrier hZ).inv),
                    ← C.tensor_comp, C.id_comp, (C.assoc Bbar.carrier Bbar.carrier hZ).hom_inv,
                    C.tensor_id, C.id_comp]
            _ = C.comp (C.comp (C.comp (C.tensorHom Bbar.mul (C.id hZ))
                  (C.assoc Bbar.carrier Bbar.carrier hZ).inv)
                  (C.comp (C.tensorHom (C.id Bbar.carrier)
                    (C.comp (C.tensorHom Bbar.mul (C.id hZ))
                      (C.assoc Bbar.carrier Bbar.carrier hZ).inv))
                    (C.assoc Bbar.carrier Bbar.carrier (C.tensorObj Bbar.carrier hZ)).hom))
                  (C.assoc (C.tensorObj Bbar.carrier Bbar.carrier) Bbar.carrier hZ).hom := by
                  simp only [C.comp_assoc]
                  rw [← C.comp_assoc (C.tensorHom (C.id Bbar.carrier) (C.tensorHom Bbar.mul (C.id hZ))),
                    ← C.tensor_comp, C.id_comp]
  | cons c r' =>
    have hne : mulWordList (c :: r') w₃ ≠ [] := mulWordList_ne_nil c r' w₃
    let A₀ := letterObj Abar Bbar a
    let mu := letterMul Abar Bbar a
    let Y := T Abar Bbar (c :: r')
    let Z := T Abar Bbar w₃
    let W := T Abar Bbar (mulWordList (c :: r') w₃)
    let m := mulMorph Abar Bbar (c :: r') w₃
    have hRHS_eq := mulMorph_single_cons_eq_ne_nil Abar Bbar a hne
    have hL_step :
        C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc [a] (a :: c :: r') w₃)))
          (C.comp (mulMorph Abar Bbar (mulWordList [a] (a :: c :: r')) w₃)
            (C.tensorHom (mulMorph Abar Bbar [a] (a :: c :: r')) (C.id Z))) =
        C.comp (eqToHom (C := C.toCat) (by
            rw [mulWordList_cons_of_ne_nil a (List.cons_ne_nil c r') w₃,
              mulWordList_single_cons_eq, T_cons_of_ne_nil Abar Bbar a hne]))
          (C.comp (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom)
            (C.tensorHom (C.comp (C.tensorHom mu (C.id Y)) (C.assoc A₀ A₀ Y).inv) (C.id Z))) := by
      cases a <;>
      · change C.comp (C.id _) (C.comp (C.comp (eqToHom (C := C.toCat) _)
            (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom))
            (C.tensorHom (C.comp (C.tensorHom mu (C.id Y)) (C.assoc A₀ A₀ Y).inv) (C.id Z))) = _
        rw [C.id_comp, C.comp_assoc]; rfl
    have hR_step :
        C.comp (mulMorph Abar Bbar [a] (mulWordList (a :: c :: r') w₃))
          (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (a :: c :: r') w₃))
            (C.assoc A₀ (T Abar Bbar (a :: c :: r')) Z).hom) =
        C.comp (eqToHom (C := C.toCat) (by
            rw [mulWordList_cons_of_ne_nil a (List.cons_ne_nil c r') w₃,
              mulWordList_single_cons_eq, T_cons_of_ne_nil Abar Bbar a hne]))
          (C.comp (C.tensorHom mu (C.id W))
            (C.comp (C.assoc A₀ A₀ W).inv
              (C.comp (C.tensorHom (C.id A₀) (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom))
                (C.assoc A₀ (C.tensorObj A₀ Y) Z).hom))) := by
      change C.comp (mulMorph Abar Bbar [a] (a :: mulWordList (c :: r') w₃))
          (C.comp (C.tensorHom (C.id A₀)
              (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne).symm)
                (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom)))
            (C.assoc A₀ (C.tensorObj A₀ Y) Z).hom) = _
      rw [hRHS_eq]
      have hcancel :
          C.comp (C.tensorHom (C.id A₀) (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne)))
            (C.tensorHom (C.id A₀)
              (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne).symm)
                (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom))) =
          C.tensorHom (C.id A₀) (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom) := by
        rw [← C.tensor_comp, C.id_comp, ← C.comp_assoc, eqToHom_inv', C.id_comp]
      have heq_rhs : C.tensorObj A₀ W = T Abar Bbar (mulWordList [a] (a :: mulWordList (c :: r') w₃)) := by
        rw [mulWordList_single_cons_eq, T_cons_of_ne_nil Abar Bbar a hne]
      change C.comp (C.comp (eqToHom (C := C.toCat) heq_rhs)
          (C.comp (C.tensorHom mu (C.id W))
            (C.comp (C.assoc A₀ A₀ W).inv
              (C.tensorHom (C.id A₀) (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne))))))
          (C.comp (C.tensorHom (C.id A₀)
              (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne).symm)
                (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom)))
            (C.assoc A₀ (C.tensorObj A₀ Y) Z).hom) = _
      simp only [C.comp_assoc]
      rw [← C.comp_assoc (C.tensorHom (C.id A₀) (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne))),
        hcancel]
      rfl
    rw [hL_step, hR_step]
    apply congrArg (C.comp _)
    calc
      C.comp (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom)
          (C.tensorHom (C.comp (C.tensorHom mu (C.id Y)) (C.assoc A₀ A₀ Y).inv) (C.id Z))
        = C.comp (C.tensorHom (C.id A₀) m)
            (C.comp (C.assoc A₀ Y Z).hom
              (C.comp (C.tensorHom (C.tensorHom mu (C.id Y)) (C.id Z))
                (C.tensorHom (C.assoc A₀ A₀ Y).inv (C.id Z)))) := by
            rw [C.comp_assoc, ← C.tensor_comp, C.id_comp]
      _ = C.comp (C.tensorHom (C.id A₀) m)
            (C.comp (C.tensorHom mu (C.tensorHom (C.id Y) (C.id Z)))
              (C.comp (C.assoc (C.tensorObj A₀ A₀) Y Z).hom
                (C.tensorHom (C.assoc A₀ A₀ Y).inv (C.id Z)))) := by
            rw [← C.comp_assoc (C.assoc A₀ Y Z).hom, C.assoc_nat mu (C.id Y) (C.id Z), C.comp_assoc]
      _ = C.comp (C.tensorHom mu m)
            (C.comp (C.assoc (C.tensorObj A₀ A₀) Y Z).hom
              (C.tensorHom (C.assoc A₀ A₀ Y).inv (C.id Z))) := by
            rw [← C.comp_assoc, C.tensor_id, ← C.tensor_comp, C.id_comp, C.comp_id]
      _ = C.comp (C.tensorHom mu (C.id W))
            (C.comp (C.tensorHom (C.id (C.tensorObj A₀ A₀)) m)
              (C.comp (C.assoc (C.tensorObj A₀ A₀) Y Z).hom
                (C.tensorHom (C.assoc A₀ A₀ Y).inv (C.id Z)))) := by
            rw [← C.comp_assoc (C.tensorHom mu (C.id W)), ← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (C.tensorHom mu (C.id W))
            (C.comp (C.assoc A₀ A₀ W).inv
              (C.comp (C.tensorHom (C.id A₀) (C.tensorHom (C.id A₀) m))
                (C.comp (C.assoc A₀ A₀ (C.tensorObj Y Z)).hom
                  (C.comp (C.assoc (C.tensorObj A₀ A₀) Y Z).hom
                    (C.tensorHom (C.assoc A₀ A₀ Y).inv (C.id Z)))))) := by
            rw [← C.comp_assoc (C.tensorHom (C.id A₀) (C.tensorHom (C.id A₀) m)),
              ← C.assoc_nat (C.id A₀) (C.id A₀) m]
            simp only [C.comp_assoc]
            rw [← C.comp_assoc (C.assoc A₀ A₀ W).inv, (C.assoc A₀ A₀ W).hom_inv, C.id_comp,
              C.tensor_id]
      _ = C.comp (C.tensorHom mu (C.id W))
            (C.comp (C.assoc A₀ A₀ W).inv
              (C.comp (C.tensorHom (C.id A₀) (C.comp (C.tensorHom (C.id A₀) m) (C.assoc A₀ Y Z).hom))
                (C.assoc A₀ (C.tensorObj A₀ Y) Z).hom)) := by
            have hp := C.pentagon A₀ A₀ Y Z
            rw [← C.comp_assoc (C.assoc A₀ A₀ (C.tensorObj Y Z)).hom, hp]
            simp only [C.comp_assoc]
            rw [← C.tensor_comp (C.assoc A₀ A₀ Y).hom, (C.assoc A₀ A₀ Y).inv_hom, C.id_comp,
              C.tensor_id, C.comp_id,
              ← C.comp_assoc (C.tensorHom (C.id A₀) (C.tensorHom (C.id A₀) m)),
              ← C.tensor_comp, C.id_comp]

lemma mulMorph_assoc (w₁ w₂ w₃ : List Bool) :
    C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc w₁ w₂ w₃)))
      (C.comp (mulMorph Abar Bbar (mulWordList w₁ w₂) w₃)
        (C.tensorHom (mulMorph Abar Bbar w₁ w₂) (C.id (T Abar Bbar w₃)))) =
    C.comp (mulMorph Abar Bbar w₁ (mulWordList w₂ w₃))
      (C.comp (C.tensorHom (C.id (T Abar Bbar w₁)) (mulMorph Abar Bbar w₂ w₃))
        (C.assoc (T Abar Bbar w₁) (T Abar Bbar w₂) (T Abar Bbar w₃)).hom) := by
  match w₁ with
  | [] =>
    change C.comp (C.id _)
        (C.comp (mulMorph Abar Bbar w₂ w₃)
          (C.tensorHom (C.leftUnitor (T Abar Bbar w₂)).hom (C.id (T Abar Bbar w₃)))) =
      C.comp (C.leftUnitor (T Abar Bbar (mulWordList w₂ w₃))).hom
        (C.comp (C.tensorHom (C.id C.unit) (mulMorph Abar Bbar w₂ w₃))
          (C.assoc C.unit (T Abar Bbar w₂) (T Abar Bbar w₃)).hom)
    rw [C.id_comp, ← C.comp_assoc, C.leftUnitor_nat, C.comp_assoc,
      leftUnitor_tensor (C := C.toMonoidalCat)]
  | [a] =>
    cases w₂ with
    | nil =>
      change C.comp (C.id _)
          (C.comp (mulMorph Abar Bbar [a] w₃)
            (C.tensorHom (C.rightUnitor (letterObj Abar Bbar a)).hom (C.id (T Abar Bbar w₃)))) =
        C.comp (mulMorph Abar Bbar [a] w₃)
          (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (C.leftUnitor (T Abar Bbar w₃)).hom)
            (C.assoc (letterObj Abar Bbar a) C.unit (T Abar Bbar w₃)).hom)
      rw [C.id_comp]
      exact congrArg (C.comp (mulMorph Abar Bbar [a] w₃))
        (C.triangle (letterObj Abar Bbar a) (T Abar Bbar w₃)).symm
    | cons b r₂ =>
      cases a <;> cases b
      · exact mulMorph_single_cons_eq_aux Abar Bbar false r₂ w₃
      · have hne : mulWordList (true :: r₂) w₃ ≠ [] := mulWordList_ne_nil true r₂ w₃
        have h1 : mulMorph Abar Bbar [false] (true :: r₂) =
            C.id (C.tensorObj Abar.carrier (T Abar Bbar (true :: r₂))) := by
          cases r₂ <;> rfl
        have h2 := mulMorph_single_ne_of_head Abar Bbar false true (by decide)
          (mulWordList (true :: r₂) w₃) (mulWordList_head true r₂ w₃)
        have h3 :
            mulMorph Abar Bbar (false :: true :: r₂) w₃ =
              C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar false hne).symm)
                (C.comp (C.tensorHom (C.id Abar.carrier) (mulMorph Abar Bbar (true :: r₂) w₃))
                  (C.assoc Abar.carrier (T Abar Bbar (true :: r₂)) (T Abar Bbar w₃)).hom) := rfl
        change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar)
            (mulWordList_assoc [false] (true :: r₂) w₃)))
            (C.comp (mulMorph Abar Bbar (false :: true :: r₂) w₃)
              (C.tensorHom (mulMorph Abar Bbar [false] (true :: r₂)) (C.id (T Abar Bbar w₃)))) =
          C.comp (mulMorph Abar Bbar [false] (mulWordList (true :: r₂) w₃))
            (C.comp (C.tensorHom (C.id Abar.carrier) (mulMorph Abar Bbar (true :: r₂) w₃))
              (C.assoc Abar.carrier (T Abar Bbar (true :: r₂)) (T Abar Bbar w₃)).hom)
        rw [h1, h2, h3]
        change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar)
            (mulWordList_assoc [false] (true :: r₂) w₃)))
            (C.comp (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar false hne).symm)
                (C.comp (C.tensorHom (C.id Abar.carrier) (mulMorph Abar Bbar (true :: r₂) w₃))
                  (C.assoc Abar.carrier (T Abar Bbar (true :: r₂)) (T Abar Bbar w₃)).hom))
              (C.tensorHom (C.id (C.tensorObj Abar.carrier (T Abar Bbar (true :: r₂)))) (C.id (T Abar Bbar w₃)))) = _
        rw [C.tensor_id, C.comp_id, ← C.comp_assoc]
        apply congrArg (fun f => C.comp f _)
        change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar)
            (mulWordList_assoc [false] (true :: r₂) w₃)))
            (eqToHom (C := C.toCat) (show C.tensorObj Abar.carrier (T Abar Bbar (mulWordList (true :: r₂) w₃)) =
              T Abar Bbar (mulWordList (mulWordList [false] (true :: r₂)) w₃) from
              (T_cons_of_ne_nil Abar Bbar false hne).symm)) = _
        rw [eqToHom_trans]; rfl
      · have hne : mulWordList (false :: r₂) w₃ ≠ [] := mulWordList_ne_nil false r₂ w₃
        have h1 : mulMorph Abar Bbar [true] (false :: r₂) =
            C.id (C.tensorObj Bbar.carrier (T Abar Bbar (false :: r₂))) := by
          cases r₂ <;> rfl
        have h2 := mulMorph_single_ne_of_head Abar Bbar true false (by decide)
          (mulWordList (false :: r₂) w₃) (mulWordList_head false r₂ w₃)
        have h3 :
            mulMorph Abar Bbar (true :: false :: r₂) w₃ =
              C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar true hne).symm)
                (C.comp (C.tensorHom (C.id Bbar.carrier) (mulMorph Abar Bbar (false :: r₂) w₃))
                  (C.assoc Bbar.carrier (T Abar Bbar (false :: r₂)) (T Abar Bbar w₃)).hom) := rfl
        change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar)
            (mulWordList_assoc [true] (false :: r₂) w₃)))
            (C.comp (mulMorph Abar Bbar (true :: false :: r₂) w₃)
              (C.tensorHom (mulMorph Abar Bbar [true] (false :: r₂)) (C.id (T Abar Bbar w₃)))) =
          C.comp (mulMorph Abar Bbar [true] (mulWordList (false :: r₂) w₃))
            (C.comp (C.tensorHom (C.id Bbar.carrier) (mulMorph Abar Bbar (false :: r₂) w₃))
              (C.assoc Bbar.carrier (T Abar Bbar (false :: r₂)) (T Abar Bbar w₃)).hom)
        rw [h1, h2, h3]
        change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar)
            (mulWordList_assoc [true] (false :: r₂) w₃)))
            (C.comp (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar true hne).symm)
                (C.comp (C.tensorHom (C.id Bbar.carrier) (mulMorph Abar Bbar (false :: r₂) w₃))
                  (C.assoc Bbar.carrier (T Abar Bbar (false :: r₂)) (T Abar Bbar w₃)).hom))
              (C.tensorHom (C.id (C.tensorObj Bbar.carrier (T Abar Bbar (false :: r₂)))) (C.id (T Abar Bbar w₃)))) = _
        rw [C.tensor_id, C.comp_id, ← C.comp_assoc]
        apply congrArg (fun f => C.comp f _)
        change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar)
            (mulWordList_assoc [true] (false :: r₂) w₃)))
            (eqToHom (C := C.toCat) (show C.tensorObj Bbar.carrier (T Abar Bbar (mulWordList (false :: r₂) w₃)) =
              T Abar Bbar (mulWordList (mulWordList [true] (false :: r₂)) w₃) from
              (T_cons_of_ne_nil Abar Bbar true hne).symm)) = _
        rw [eqToHom_trans]; rfl
      · exact mulMorph_single_cons_eq_aux Abar Bbar true r₂ w₃
  | a :: b :: r₁ =>
    have ih := mulMorph_assoc (b :: r₁) w₂ w₃
    have hne12 : mulWordList (b :: r₁) w₂ ≠ [] := mulWordList_ne_nil b r₁ w₂
    have hne123_L : mulWordList (mulWordList (b :: r₁) w₂) w₃ ≠ [] := by
      rcases mulWordList_head b r₁ w₂ with ⟨s, hs⟩
      rw [hs]
      exact mulWordList_ne_nil b s w₃
    have hne123_R : mulWordList (b :: r₁) (mulWordList w₂ w₃) ≠ [] :=
      mulWordList_ne_nil b r₁ (mulWordList w₂ w₃)
    have hL_step := mulMorph_cons_of_ne_nil Abar Bbar a hne12 w₃ hne123_L
    let A₀ := letterObj Abar Bbar a
    let X := T Abar Bbar (b :: r₁)
    let Y := T Abar Bbar w₂
    let Z := T Abar Bbar w₃
    change C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (a :: b :: r₁) w₂ w₃)))
        (C.comp (mulMorph Abar Bbar (a :: mulWordList (b :: r₁) w₂) w₃)
          (C.tensorHom (mulMorph Abar Bbar (a :: b :: r₁) w₂) (C.id Z))) =
      C.comp (mulMorph Abar Bbar (a :: b :: r₁) (mulWordList w₂ w₃))
        (C.comp (C.tensorHom (C.id (C.tensorObj A₀ X)) (mulMorph Abar Bbar w₂ w₃))
          (C.assoc (C.tensorObj A₀ X) Y Z).hom)
    rw [hL_step]
    have hmul12 :
        mulMorph Abar Bbar (a :: b :: r₁) w₂ =
          C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne12).symm)
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
              (C.assoc A₀ X Y).hom) := rfl
    have heqR : C.tensorObj A₀ (T Abar Bbar (mulWordList (b :: r₁) (mulWordList w₂ w₃))) =
        T Abar Bbar (mulWordList (a :: b :: r₁) (mulWordList w₂ w₃)) :=
      (T_cons_of_ne_nil Abar Bbar a hne123_R).symm
    have hmul123R :
        mulMorph Abar Bbar (a :: b :: r₁) (mulWordList w₂ w₃) =
          C.comp (eqToHom (C := C.toCat) heqR)
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) (mulWordList w₂ w₃)))
              (C.assoc A₀ X (T Abar Bbar (mulWordList w₂ w₃))).hom) := rfl
    rw [hmul12, hmul123R]
    have heq_outer :
        C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (a :: b :: r₁) w₂ w₃)))
          (eqToHom (C := C.toCat) (by
            change C.tensorObj A₀ (T Abar Bbar (mulWordList (mulWordList (b :: r₁) w₂) w₃)) =
              T Abar Bbar (mulWordList (a :: mulWordList (b :: r₁) w₂) w₃)
            rw [mulWordList_cons_of_ne_nil a hne12 w₃, T_cons_of_ne_nil Abar Bbar a hne123_L])) =
        C.comp (eqToHom (C := C.toCat) heqR)
          (C.tensorHom (C.id A₀)
            (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (b :: r₁) w₂ w₃)))) := by
      rw [eqToHom_trans, eqToHom_tensor_right, eqToHom_trans]
    have heq_inner :
        C.comp (C.tensorHom (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne12)) (C.id Z))
          (C.tensorHom
            (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne12).symm)
              (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
                (C.assoc A₀ X Y).hom))
            (C.id Z)) =
        C.tensorHom
          (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
            (C.assoc A₀ X Y).hom)
          (C.id Z) := by
      rw [← C.tensor_comp, C.id_comp, ← C.comp_assoc, eqToHom_inv', C.id_comp]
    have hstep0 :
        C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (a :: b :: r₁) w₂ w₃)))
          (C.comp (C.comp (eqToHom (C := C.toCat) (by
              change C.tensorObj A₀ (T Abar Bbar (mulWordList (mulWordList (b :: r₁) w₂) w₃)) =
                T Abar Bbar (mulWordList (a :: mulWordList (b :: r₁) w₂) w₃)
              rw [mulWordList_cons_of_ne_nil a hne12 w₃, T_cons_of_ne_nil Abar Bbar a hne123_L]))
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (mulWordList (b :: r₁) w₂) w₃))
              (C.comp (C.assoc A₀ (T Abar Bbar (mulWordList (b :: r₁) w₂)) Z).hom
                (C.tensorHom (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne12)) (C.id Z)))))
            (C.tensorHom
              (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne12).symm)
                (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
                  (C.assoc A₀ X Y).hom))
              (C.id Z))) =
        C.comp (C.comp (eqToHom (C := C.toCat) heqR)
            (C.tensorHom (C.id A₀)
              (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (b :: r₁) w₂ w₃)))))
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (mulWordList (b :: r₁) w₂) w₃))
              (C.comp (C.assoc A₀ (T Abar Bbar (mulWordList (b :: r₁) w₂)) Z).hom
                (C.tensorHom
                  (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
                    (C.assoc A₀ X Y).hom)
                  (C.id Z)))) := by
      simp only [C.comp_assoc]
      rw [← C.comp_assoc (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (a :: b :: r₁) w₂ w₃))),
        heq_outer]
      simp only [C.comp_assoc]
      rw [heq_inner]
    calc
      C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (a :: b :: r₁) w₂ w₃)))
          (C.comp (C.comp (eqToHom (C := C.toCat) (by
              change C.tensorObj A₀ (T Abar Bbar (mulWordList (mulWordList (b :: r₁) w₂) w₃)) =
                T Abar Bbar (mulWordList (a :: mulWordList (b :: r₁) w₂) w₃)
              rw [mulWordList_cons_of_ne_nil a hne12 w₃, T_cons_of_ne_nil Abar Bbar a hne123_L]))
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (mulWordList (b :: r₁) w₂) w₃))
              (C.comp (C.assoc A₀ (T Abar Bbar (mulWordList (b :: r₁) w₂)) Z).hom
                (C.tensorHom (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne12)) (C.id Z)))))
            (C.tensorHom
              (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne12).symm)
                (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
                  (C.assoc A₀ X Y).hom))
              (C.id Z)))
        = C.comp (C.comp (eqToHom (C := C.toCat) heqR)
            (C.tensorHom (C.id A₀)
              (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (b :: r₁) w₂ w₃)))))
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (mulWordList (b :: r₁) w₂) w₃))
              (C.comp (C.assoc A₀ (T Abar Bbar (mulWordList (b :: r₁) w₂)) Z).hom
                (C.tensorHom
                  (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
                    (C.assoc A₀ X Y).hom)
                  (C.id Z)))) := hstep0
      _ = C.comp (eqToHom (C := C.toCat) heqR)
            (C.comp (C.tensorHom (C.id A₀)
                (C.comp (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_assoc (b :: r₁) w₂ w₃)))
                  (C.comp (mulMorph Abar Bbar (mulWordList (b :: r₁) w₂) w₃)
                    (C.tensorHom (mulMorph Abar Bbar (b :: r₁) w₂) (C.id Z)))))
              (C.comp (C.assoc A₀ (C.tensorObj X Y) Z).hom
                (C.tensorHom (C.assoc A₀ X Y).hom (C.id Z)))) := by
          have hstep :
              C.comp (C.assoc A₀ (T Abar Bbar (mulWordList (b :: r₁) w₂)) Z).hom
                (C.tensorHom
                  (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
                    (C.assoc A₀ X Y).hom)
                  (C.id Z)) =
              C.comp (C.tensorHom (C.id A₀) (C.tensorHom (mulMorph Abar Bbar (b :: r₁) w₂) (C.id Z)))
                (C.comp (C.assoc A₀ (C.tensorObj X Y) Z).hom
                  (C.tensorHom (C.assoc A₀ X Y).hom (C.id Z))) := by
            have hid :
                C.tensorHom
                  (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂))
                    (C.assoc A₀ X Y).hom)
                  (C.id Z) =
                C.comp (C.tensorHom (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂)) (C.id Z))
                  (C.tensorHom (C.assoc A₀ X Y).hom (C.id Z)) := by
              rw [← C.tensor_comp, C.id_comp]
            rw [hid, ← C.comp_assoc,
              C.assoc_nat (C.id A₀) (mulMorph Abar Bbar (b :: r₁) w₂) (C.id Z), C.comp_assoc]
          rw [hstep]
          simp only [C.comp_assoc]
          rw [← C.comp_assoc (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (mulWordList (b :: r₁) w₂) w₃)),
            ← C.tensor_comp, C.id_comp,
            ← C.comp_assoc (C.tensorHom (C.id A₀) (eqToHom _)), ← C.tensor_comp, C.id_comp]
      _ = C.comp (eqToHom (C := C.toCat) heqR)
            (C.comp (C.tensorHom (C.id A₀)
                (C.comp (mulMorph Abar Bbar (b :: r₁) (mulWordList w₂ w₃))
                  (C.comp (C.tensorHom (C.id X) (mulMorph Abar Bbar w₂ w₃))
                    (C.assoc X Y Z).hom)))
              (C.comp (C.assoc A₀ (C.tensorObj X Y) Z).hom
                (C.tensorHom (C.assoc A₀ X Y).hom (C.id Z)))) := by
          rw [ih]
      _ = C.comp (eqToHom (C := C.toCat) heqR)
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) (mulWordList w₂ w₃)))
              (C.comp (C.tensorHom (C.id A₀) (C.tensorHom (C.id X) (mulMorph Abar Bbar w₂ w₃)))
                (C.comp (C.assoc A₀ X (C.tensorObj Y Z)).hom
                  (C.assoc (C.tensorObj A₀ X) Y Z).hom))) := by
          have hsplit :
              C.tensorHom (C.id A₀)
                (C.comp (mulMorph Abar Bbar (b :: r₁) (mulWordList w₂ w₃))
                  (C.comp (C.tensorHom (C.id X) (mulMorph Abar Bbar w₂ w₃)) (C.assoc X Y Z).hom)) =
              C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) (mulWordList w₂ w₃)))
                (C.comp (C.tensorHom (C.id A₀) (C.tensorHom (C.id X) (mulMorph Abar Bbar w₂ w₃)))
                  (C.tensorHom (C.id A₀) (C.assoc X Y Z).hom)) := by
            rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.id_comp]
          rw [hsplit, C.comp_assoc, C.comp_assoc, ← C.pentagon A₀ X Y Z]
      _ = C.comp (eqToHom (C := C.toCat) heqR)
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) (mulWordList w₂ w₃)))
              (C.comp (C.assoc A₀ X (T Abar Bbar (mulWordList w₂ w₃))).hom
                (C.comp (C.tensorHom (C.id (C.tensorObj A₀ X)) (mulMorph Abar Bbar w₂ w₃))
                  (C.assoc (C.tensorObj A₀ X) Y Z).hom))) := by
          rw [← C.comp_assoc (C.tensorHom (C.id A₀) (C.tensorHom (C.id X) (mulMorph Abar Bbar w₂ w₃))),
            ← C.assoc_nat (C.id A₀) (C.id X) (mulMorph Abar Bbar w₂ w₃),
            C.tensor_id, C.comp_assoc]
      _ = C.comp (C.comp (eqToHom (C := C.toCat) heqR)
            (C.comp (C.tensorHom (C.id A₀) (mulMorph Abar Bbar (b :: r₁) (mulWordList w₂ w₃)))
              (C.assoc A₀ X (T Abar Bbar (mulWordList w₂ w₃))).hom))
            (C.comp (C.tensorHom (C.id (C.tensorObj A₀ X)) (mulMorph Abar Bbar w₂ w₃))
              (C.assoc (C.tensorObj A₀ X) Y Z).hom) := by
          simp only [C.comp_assoc]

private lemma isAlt_single (a : Bool) : IsAlt [a] := trivial

/-- The family `w ↦ T(w.1)` indexed by `AltWord`. -/
abbrev altFam : AltWord → C.Obj :=
  fun w => T Abar Bbar w.1

/-- The explicit alternating-tensor associative algebra `P` with carrier `altCoprodObj C Ā B̄`. -/
def altAlg : AssocAlg C.toMonoidalCat where
  carrier := altCoprodObj C Abar.carrier Bbar.carrier
  unitMap := C.coprodIn (altFam Abar Bbar) ⟨[], trivial⟩
  mul := coprodTensorDesc (altFam Abar Bbar) (altFam Abar Bbar) (fun w₁ w₂ =>
    C.comp (C.coprodIn (altFam Abar Bbar) (mulWord w₁ w₂))
      (mulMorph Abar Bbar w₁.1 w₂.1))
  mul_assoc := by
    dsimp only [altCoprodObj]
    apply coprodTriple_uniq (altFam Abar Bbar) (altFam Abar Bbar) (altFam Abar Bbar)
    intro w₁ w₂ w₃
    let mDesc := coprodTensorDesc (altFam Abar Bbar) (altFam Abar Bbar) (fun u v =>
      C.comp (C.coprodIn (altFam Abar Bbar) (mulWord u v)) (mulMorph Abar Bbar u.1 v.1))
    have hL :
        C.comp mDesc
          (C.comp (C.tensorHom mDesc (C.id _))
            (C.tensorHom (C.tensorHom (C.coprodIn (altFam Abar Bbar) w₁)
              (C.coprodIn (altFam Abar Bbar) w₂)) (C.coprodIn (altFam Abar Bbar) w₃))) =
        C.comp (C.coprodIn (altFam Abar Bbar) (mulWord (mulWord w₁ w₂) w₃))
          (C.comp (mulMorph Abar Bbar (mulWordList w₁.1 w₂.1) w₃.1)
            (C.tensorHom (mulMorph Abar Bbar w₁.1 w₂.1) (C.id (T Abar Bbar w₃.1)))) := by
      rw [← C.tensor_comp, C.id_comp, coprodTensorDesc_in]
      have hsplit :
          C.tensorHom (C.comp (C.coprodIn (altFam Abar Bbar) (mulWord w₁ w₂))
              (mulMorph Abar Bbar w₁.1 w₂.1))
            (C.coprodIn (altFam Abar Bbar) w₃) =
          C.comp (C.tensorHom (C.coprodIn (altFam Abar Bbar) (mulWord w₁ w₂))
              (C.coprodIn (altFam Abar Bbar) w₃))
            (C.tensorHom (mulMorph Abar Bbar w₁.1 w₂.1) (C.id (T Abar Bbar w₃.1))) := by
        dsimp only [altFam, mulWord]
        rw [← C.tensor_comp, C.comp_id]
      rw [hsplit, ← C.comp_assoc, coprodTensorDesc_in]
      exact C.comp_assoc _ _ _
    have hR :
        C.comp mDesc
          (C.comp (C.comp (C.tensorHom (C.id _) mDesc) (C.assoc _ _ _).hom)
            (C.tensorHom (C.tensorHom (C.coprodIn (altFam Abar Bbar) w₁)
              (C.coprodIn (altFam Abar Bbar) w₂)) (C.coprodIn (altFam Abar Bbar) w₃))) =
        C.comp (C.coprodIn (altFam Abar Bbar) (mulWord w₁ (mulWord w₂ w₃)))
          (C.comp (mulMorph Abar Bbar w₁.1 (mulWordList w₂.1 w₃.1))
            (C.comp (C.tensorHom (C.id (T Abar Bbar w₁.1)) (mulMorph Abar Bbar w₂.1 w₃.1))
              (C.assoc (T Abar Bbar w₁.1) (T Abar Bbar w₂.1) (T Abar Bbar w₃.1)).hom)) := by
      rw [C.comp_assoc (C.tensorHom (C.id _) mDesc),
        C.assoc_nat (C.coprodIn (altFam Abar Bbar) w₁)
          (C.coprodIn (altFam Abar Bbar) w₂) (C.coprodIn (altFam Abar Bbar) w₃),
        ← C.comp_assoc (C.tensorHom (C.id _) mDesc), ← C.tensor_comp, C.id_comp,
        coprodTensorDesc_in]
      have hsplit :
          C.tensorHom (C.coprodIn (altFam Abar Bbar) w₁)
            (C.comp (C.coprodIn (altFam Abar Bbar) (mulWord w₂ w₃))
              (mulMorph Abar Bbar w₂.1 w₃.1)) =
          C.comp (C.tensorHom (C.coprodIn (altFam Abar Bbar) w₁)
              (C.coprodIn (altFam Abar Bbar) (mulWord w₂ w₃)))
            (C.tensorHom (C.id (T Abar Bbar w₁.1)) (mulMorph Abar Bbar w₂.1 w₃.1)) := by
        dsimp only [altFam, mulWord]
        rw [← C.tensor_comp, C.comp_id]
      rw [hsplit, ← C.comp_assoc, ← C.comp_assoc, coprodTensorDesc_in]
      dsimp only [altFam, mulWord]
      rw [C.comp_assoc, C.comp_assoc]
    change C.comp (C.comp mDesc (C.tensorHom mDesc (C.id _))) _ =
      C.comp (C.comp mDesc (C.comp (C.tensorHom (C.id _) mDesc) (C.assoc _ _ _).hom)) _
    rw [C.comp_assoc, hL, C.comp_assoc, hR]
    have hw : mulWord (mulWord w₁ w₂) w₃ = mulWord w₁ (mulWord w₂ w₃) :=
      Subtype.ext (mulWordList_assoc w₁.1 w₂.1 w₃.1)
    rw [← coprodIn_eqToHom (altFam Abar Bbar) hw, C.comp_assoc]
    exact congrArg (C.comp (C.coprodIn (altFam Abar Bbar) (mulWord w₁ (mulWord w₂ w₃))))
      (mulMorph_assoc Abar Bbar w₁.1 w₂.1 w₃.1)
  unit_mul := by
    dsimp only [altCoprodObj]
    apply iso_cancel_right (C.distLeft C.unit (altFam Abar Bbar))
    apply C.coprodDesc_uniq
    intro w
    let nilW : AltWord := ⟨[], trivial⟩
    have hcomp :
        C.comp (C.tensorHom (C.coprodIn (altFam Abar Bbar) nilW)
            (C.id (C.coprodObj AltWord (altFam Abar Bbar))))
          (C.tensorHom (C.id (altFam Abar Bbar nilW)) (C.coprodIn (altFam Abar Bbar) w)) =
        C.tensorHom (C.coprodIn (altFam Abar Bbar) nilW) (C.coprodIn (altFam Abar Bbar) w) := by
      rw [← C.tensor_comp, C.comp_id, C.id_comp]
    rw [C.comp_assoc, C.comp_assoc, C.distLeft_in]
    change C.comp (coprodTensorDesc (altFam Abar Bbar) (altFam Abar Bbar)
          (fun u v => C.comp (C.coprodIn (altFam Abar Bbar) (mulWord u v))
            (mulMorph Abar Bbar u.1 v.1)))
        (C.comp (C.tensorHom (C.coprodIn (altFam Abar Bbar) nilW)
            (C.id (C.coprodObj AltWord (altFam Abar Bbar))))
          (C.tensorHom (C.id (altFam Abar Bbar nilW)) (C.coprodIn (altFam Abar Bbar) w))) = _
    rw [hcomp, coprodTensorDesc_in, C.comp_assoc, C.distLeft_in]
    exact (C.leftUnitor_nat (C.coprodIn (altFam Abar Bbar) w)).symm
  mul_unit := by
    dsimp only [altCoprodObj]
    apply iso_cancel_right (C.distRight (altFam Abar Bbar) C.unit)
    apply C.coprodDesc_uniq
    intro w
    let nilW : AltWord := ⟨[], trivial⟩
    have hcomp :
        C.comp (C.tensorHom (C.id (C.coprodObj AltWord (altFam Abar Bbar)))
            (C.coprodIn (altFam Abar Bbar) nilW))
          (C.tensorHom (C.coprodIn (altFam Abar Bbar) w) (C.id (altFam Abar Bbar nilW))) =
        C.tensorHom (C.coprodIn (altFam Abar Bbar) w) (C.coprodIn (altFam Abar Bbar) nilW) := by
      rw [← C.tensor_comp, C.id_comp, C.comp_id]
    rw [C.comp_assoc, C.comp_assoc, C.distRight_in]
    change C.comp (coprodTensorDesc (altFam Abar Bbar) (altFam Abar Bbar)
          (fun u v => C.comp (C.coprodIn (altFam Abar Bbar) (mulWord u v))
            (mulMorph Abar Bbar u.1 v.1)))
        (C.comp (C.tensorHom (C.id (C.coprodObj AltWord (altFam Abar Bbar)))
            (C.coprodIn (altFam Abar Bbar) nilW))
          (C.tensorHom (C.coprodIn (altFam Abar Bbar) w) (C.id (altFam Abar Bbar nilW)))) = _
    rw [hcomp, coprodTensorDesc_in, C.comp_assoc, C.distRight_in]
    have hw : mulWord w nilW = w := Subtype.ext (mulWordList_nil_right w.1)
    rw [← coprodIn_eqToHom (altFam Abar Bbar) hw]
    change C.comp (C.comp (C.coprodIn (altFam Abar Bbar) w)
        (eqToHom (C := C.toCat) (congrArg (T Abar Bbar) (mulWordList_nil_right w.1))))
        (mulMorph Abar Bbar w.1 []) = _
    rw [C.comp_assoc, mulMorph_nil_right Abar Bbar w.1]
    exact (C.rightUnitor_nat (C.coprodIn (altFam Abar Bbar) w)).symm

/-- Canonical algebra morphism `inl : A → altAlg Ā B̄` from a split augmented unitalization of `Ā`. -/
def altInl {A : AssocAlg C.toMonoidalCat}
    (eA : CatIso C.toCat (C.coprodObj Bool (fun b => if b then Abar.carrier else C.unit)) A.carrier)
    (heA_unit : C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) false) = A.unitMap)
    (heA_mul :
      C.comp A.mul
        (C.tensorHom
          (C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))
          (C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))) =
      C.comp (C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))
        Abar.mul) :
    AssocAlgHom A (altAlg Abar Bbar) where
  hom := C.comp
    (C.coprodDesc (F := fun b : Bool => if b then Abar.carrier else C.unit) (fun b =>
      match b with
      | false => (altAlg Abar Bbar).unitMap
      | true => C.coprodIn (altFam Abar Bbar) ⟨[false], isAlt_single false⟩))
    eA.inv
  map_unit := by
    rw [← heA_unit, C.comp_assoc, ← C.comp_assoc eA.inv, eA.hom_inv, C.id_comp, C.coprodDesc_in]
  map_mul := by
    let FA : Bool → C.Obj := fun b => if b then Abar.carrier else C.unit
    let desc : C.Hom (C.coprodObj Bool FA) (altAlg Abar Bbar).carrier :=
      C.coprodDesc (F := FA) (fun b =>
        match b with
        | false => (altAlg Abar Bbar).unitMap
        | true => C.coprodIn (altFam Abar Bbar) ⟨[false], isAlt_single false⟩)
    apply iso_cancel_right (tensorIso (C := C.toMonoidalCat) eA eA)
    apply coprodTensor_uniq FA FA
    intro b₁ b₂
    dsimp only [tensorIso]
    have hsplit :
        C.comp (C.tensorHom (C.comp desc eA.inv) (C.comp desc eA.inv))
          (C.comp (C.tensorHom eA.hom eA.hom)
            (C.tensorHom (C.coprodIn FA b₁) (C.coprodIn FA b₂))) =
        C.tensorHom (C.comp desc (C.coprodIn FA b₁)) (C.comp desc (C.coprodIn FA b₂)) := by
      rw [← C.tensor_comp, ← C.tensor_comp, C.comp_assoc desc, C.comp_assoc desc,
        ← C.comp_assoc eA.inv, ← C.comp_assoc eA.inv, eA.hom_inv, C.id_comp, C.id_comp]
    change C.comp (C.comp (C.comp (C.comp desc eA.inv) A.mul) (C.tensorHom eA.hom eA.hom))
        (C.tensorHom (C.coprodIn FA b₁) (C.coprodIn FA b₂)) =
      C.comp (C.comp (C.comp (altAlg Abar Bbar).mul
          (C.tensorHom (C.comp desc eA.inv) (C.comp desc eA.inv)))
        (C.tensorHom eA.hom eA.hom))
        (C.tensorHom (C.coprodIn FA b₁) (C.coprodIn FA b₂))
    rw [C.comp_assoc (C.comp desc eA.inv), C.comp_assoc (C.comp desc eA.inv),
      C.comp_assoc A.mul, ← C.tensor_comp,
      C.comp_assoc (altAlg Abar Bbar).mul, C.comp_assoc (altAlg Abar Bbar).mul,
      C.comp_assoc (C.tensorHom (C.comp desc eA.inv) (C.comp desc eA.inv)), hsplit]
    cases b₁ <;> cases b₂
    · rw [heA_unit, C.coprodDesc_in]; dsimp only [FA]
      have hA :
          C.comp A.mul (C.tensorHom A.unitMap A.unitMap) =
            C.comp A.unitMap (C.leftUnitor C.unit).hom := by
        have ht : C.tensorHom A.unitMap A.unitMap =
            C.comp (C.tensorHom A.unitMap (C.id A.carrier)) (C.tensorHom (C.id C.unit) A.unitMap) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, A.unit_mul, C.leftUnitor_nat]
      have hP :
          C.comp (altAlg Abar Bbar).mul
              (C.tensorHom (altAlg Abar Bbar).unitMap (altAlg Abar Bbar).unitMap) =
            C.comp (altAlg Abar Bbar).unitMap (C.leftUnitor C.unit).hom := by
        have ht : C.tensorHom (altAlg Abar Bbar).unitMap (altAlg Abar Bbar).unitMap =
            C.comp (C.tensorHom (altAlg Abar Bbar).unitMap (C.id (altAlg Abar Bbar).carrier))
              (C.tensorHom (C.id C.unit) (altAlg Abar Bbar).unitMap) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, (altAlg Abar Bbar).unit_mul, C.leftUnitor_nat]
      rw [hA, hP, ← C.comp_assoc, ← heA_unit, C.comp_assoc desc,
        ← C.comp_assoc eA.inv, eA.hom_inv, C.id_comp, C.coprodDesc_in]
    · rw [heA_unit, C.coprodDesc_in, C.coprodDesc_in]; dsimp only [FA]
      let iA : C.Hom Abar.carrier A.carrier := C.comp eA.hom (C.coprodIn FA true)
      let jA : C.Hom Abar.carrier (altAlg Abar Bbar).carrier :=
        C.coprodIn (altFam Abar Bbar) ⟨[false], isAlt_single false⟩
      have hA :
          C.comp A.mul (C.tensorHom A.unitMap iA) =
            C.comp iA (C.leftUnitor Abar.carrier).hom := by
        have ht : C.tensorHom A.unitMap iA =
            C.comp (C.tensorHom A.unitMap (C.id A.carrier)) (C.tensorHom (C.id C.unit) iA) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, A.unit_mul, C.leftUnitor_nat]
      have hP :
          C.comp (altAlg Abar Bbar).mul (C.tensorHom (altAlg Abar Bbar).unitMap jA) =
            C.comp jA (C.leftUnitor Abar.carrier).hom := by
        have ht : C.tensorHom (altAlg Abar Bbar).unitMap jA =
            C.comp (C.tensorHom (altAlg Abar Bbar).unitMap (C.id (altAlg Abar Bbar).carrier))
              (C.tensorHom (C.id C.unit) jA) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, (altAlg Abar Bbar).unit_mul, C.leftUnitor_nat]
      change C.comp (C.comp desc eA.inv) (C.comp A.mul (C.tensorHom A.unitMap iA)) =
        C.comp (altAlg Abar Bbar).mul (C.tensorHom (altAlg Abar Bbar).unitMap jA)
      rw [hA, hP, ← C.comp_assoc]
      change C.comp (C.comp (C.comp desc eA.inv) (C.comp eA.hom (C.coprodIn FA true)))
          (C.leftUnitor Abar.carrier).hom = _
      rw [C.comp_assoc desc, ← C.comp_assoc eA.inv, eA.hom_inv, C.id_comp, C.coprodDesc_in]
    · rw [heA_unit, C.coprodDesc_in, C.coprodDesc_in]; dsimp only [FA]
      let iA : C.Hom Abar.carrier A.carrier := C.comp eA.hom (C.coprodIn FA true)
      let jA : C.Hom Abar.carrier (altAlg Abar Bbar).carrier :=
        C.coprodIn (altFam Abar Bbar) ⟨[false], isAlt_single false⟩
      have hA :
          C.comp A.mul (C.tensorHom iA A.unitMap) =
            C.comp iA (C.rightUnitor Abar.carrier).hom := by
        have ht : C.tensorHom iA A.unitMap =
            C.comp (C.tensorHom (C.id A.carrier) A.unitMap) (C.tensorHom iA (C.id C.unit)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [ht, ← C.comp_assoc, A.mul_unit, C.rightUnitor_nat]
      have hP :
          C.comp (altAlg Abar Bbar).mul (C.tensorHom jA (altAlg Abar Bbar).unitMap) =
            C.comp jA (C.rightUnitor Abar.carrier).hom := by
        have ht : C.tensorHom jA (altAlg Abar Bbar).unitMap =
            C.comp (C.tensorHom (C.id (altAlg Abar Bbar).carrier) (altAlg Abar Bbar).unitMap)
              (C.tensorHom jA (C.id C.unit)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [ht, ← C.comp_assoc, (altAlg Abar Bbar).mul_unit, C.rightUnitor_nat]
      change C.comp (C.comp desc eA.inv) (C.comp A.mul (C.tensorHom iA A.unitMap)) =
        C.comp (altAlg Abar Bbar).mul (C.tensorHom jA (altAlg Abar Bbar).unitMap)
      rw [hA, hP, ← C.comp_assoc]
      change C.comp (C.comp (C.comp desc eA.inv) (C.comp eA.hom (C.coprodIn FA true)))
          (C.rightUnitor Abar.carrier).hom = _
      rw [C.comp_assoc desc, ← C.comp_assoc eA.inv, eA.hom_inv, C.id_comp, C.coprodDesc_in]
    · rw [heA_mul, C.coprodDesc_in, ← C.comp_assoc, C.comp_assoc desc,
        ← C.comp_assoc eA.inv, eA.hom_inv, C.id_comp, C.coprodDesc_in]; dsimp only
      exact (coprodTensorDesc_in (altFam Abar Bbar) (altFam Abar Bbar)
        (fun u v => C.comp (C.coprodIn (altFam Abar Bbar) (mulWord u v)) (mulMorph Abar Bbar u.1 v.1))
        ⟨[false], isAlt_single false⟩ ⟨[false], isAlt_single false⟩).symm

/-- Canonical algebra morphism `inr : B → altAlg Ā B̄` from a split augmented unitalization of `B̄`. -/
def altInr {B : AssocAlg C.toMonoidalCat}
    (eB : CatIso C.toCat (C.coprodObj Bool (fun b => if b then Bbar.carrier else C.unit)) B.carrier)
    (heB_unit : C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) false) = B.unitMap)
    (heB_mul :
      C.comp B.mul
        (C.tensorHom
          (C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) true))
          (C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) true))) =
      C.comp (C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) true))
        Bbar.mul) :
    AssocAlgHom B (altAlg Abar Bbar) where
  hom := C.comp
    (C.coprodDesc (F := fun b : Bool => if b then Bbar.carrier else C.unit) (fun b =>
      match b with
      | false => (altAlg Abar Bbar).unitMap
      | true => C.coprodIn (altFam Abar Bbar) ⟨[true], isAlt_single true⟩))
    eB.inv
  map_unit := by
    rw [← heB_unit, C.comp_assoc, ← C.comp_assoc eB.inv, eB.hom_inv, C.id_comp, C.coprodDesc_in]
  map_mul := by
    let FB : Bool → C.Obj := fun b => if b then Bbar.carrier else C.unit
    let desc : C.Hom (C.coprodObj Bool FB) (altAlg Abar Bbar).carrier :=
      C.coprodDesc (F := FB) (fun b =>
        match b with
        | false => (altAlg Abar Bbar).unitMap
        | true => C.coprodIn (altFam Abar Bbar) ⟨[true], isAlt_single true⟩)
    apply iso_cancel_right (tensorIso (C := C.toMonoidalCat) eB eB)
    apply coprodTensor_uniq FB FB
    intro b₁ b₂
    dsimp only [tensorIso]
    have hsplit :
        C.comp (C.tensorHom (C.comp desc eB.inv) (C.comp desc eB.inv))
          (C.comp (C.tensorHom eB.hom eB.hom)
            (C.tensorHom (C.coprodIn FB b₁) (C.coprodIn FB b₂))) =
        C.tensorHom (C.comp desc (C.coprodIn FB b₁)) (C.comp desc (C.coprodIn FB b₂)) := by
      rw [← C.tensor_comp, ← C.tensor_comp, C.comp_assoc desc, C.comp_assoc desc,
        ← C.comp_assoc eB.inv, ← C.comp_assoc eB.inv, eB.hom_inv, C.id_comp, C.id_comp]
    change C.comp (C.comp (C.comp (C.comp desc eB.inv) B.mul) (C.tensorHom eB.hom eB.hom))
        (C.tensorHom (C.coprodIn FB b₁) (C.coprodIn FB b₂)) =
      C.comp (C.comp (C.comp (altAlg Abar Bbar).mul
          (C.tensorHom (C.comp desc eB.inv) (C.comp desc eB.inv)))
        (C.tensorHom eB.hom eB.hom))
        (C.tensorHom (C.coprodIn FB b₁) (C.coprodIn FB b₂))
    rw [C.comp_assoc (C.comp desc eB.inv), C.comp_assoc (C.comp desc eB.inv),
      C.comp_assoc B.mul, ← C.tensor_comp,
      C.comp_assoc (altAlg Abar Bbar).mul, C.comp_assoc (altAlg Abar Bbar).mul,
      C.comp_assoc (C.tensorHom (C.comp desc eB.inv) (C.comp desc eB.inv)), hsplit]
    cases b₁ <;> cases b₂
    · rw [heB_unit, C.coprodDesc_in]; dsimp only [FB]
      have hB :
          C.comp B.mul (C.tensorHom B.unitMap B.unitMap) =
            C.comp B.unitMap (C.leftUnitor C.unit).hom := by
        have ht : C.tensorHom B.unitMap B.unitMap =
            C.comp (C.tensorHom B.unitMap (C.id B.carrier)) (C.tensorHom (C.id C.unit) B.unitMap) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, B.unit_mul, C.leftUnitor_nat]
      have hP :
          C.comp (altAlg Abar Bbar).mul
              (C.tensorHom (altAlg Abar Bbar).unitMap (altAlg Abar Bbar).unitMap) =
            C.comp (altAlg Abar Bbar).unitMap (C.leftUnitor C.unit).hom := by
        have ht : C.tensorHom (altAlg Abar Bbar).unitMap (altAlg Abar Bbar).unitMap =
            C.comp (C.tensorHom (altAlg Abar Bbar).unitMap (C.id (altAlg Abar Bbar).carrier))
              (C.tensorHom (C.id C.unit) (altAlg Abar Bbar).unitMap) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, (altAlg Abar Bbar).unit_mul, C.leftUnitor_nat]
      rw [hB, hP, ← C.comp_assoc, ← heB_unit, C.comp_assoc desc,
        ← C.comp_assoc eB.inv, eB.hom_inv, C.id_comp, C.coprodDesc_in]
    · rw [heB_unit, C.coprodDesc_in, C.coprodDesc_in]; dsimp only [FB]
      let iB : C.Hom Bbar.carrier B.carrier := C.comp eB.hom (C.coprodIn FB true)
      let jB : C.Hom Bbar.carrier (altAlg Abar Bbar).carrier :=
        C.coprodIn (altFam Abar Bbar) ⟨[true], isAlt_single true⟩
      have hB :
          C.comp B.mul (C.tensorHom B.unitMap iB) =
            C.comp iB (C.leftUnitor Bbar.carrier).hom := by
        have ht : C.tensorHom B.unitMap iB =
            C.comp (C.tensorHom B.unitMap (C.id B.carrier)) (C.tensorHom (C.id C.unit) iB) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, B.unit_mul, C.leftUnitor_nat]
      have hP :
          C.comp (altAlg Abar Bbar).mul (C.tensorHom (altAlg Abar Bbar).unitMap jB) =
            C.comp jB (C.leftUnitor Bbar.carrier).hom := by
        have ht : C.tensorHom (altAlg Abar Bbar).unitMap jB =
            C.comp (C.tensorHom (altAlg Abar Bbar).unitMap (C.id (altAlg Abar Bbar).carrier))
              (C.tensorHom (C.id C.unit) jB) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
        rw [ht, ← C.comp_assoc, (altAlg Abar Bbar).unit_mul, C.leftUnitor_nat]
      change C.comp (C.comp desc eB.inv) (C.comp B.mul (C.tensorHom B.unitMap iB)) =
        C.comp (altAlg Abar Bbar).mul (C.tensorHom (altAlg Abar Bbar).unitMap jB)
      rw [hB, hP, ← C.comp_assoc]
      change C.comp (C.comp (C.comp desc eB.inv) (C.comp eB.hom (C.coprodIn FB true)))
          (C.leftUnitor Bbar.carrier).hom = _
      rw [C.comp_assoc desc, ← C.comp_assoc eB.inv, eB.hom_inv, C.id_comp, C.coprodDesc_in]
    · rw [heB_unit, C.coprodDesc_in, C.coprodDesc_in]; dsimp only [FB]
      let iB : C.Hom Bbar.carrier B.carrier := C.comp eB.hom (C.coprodIn FB true)
      let jB : C.Hom Bbar.carrier (altAlg Abar Bbar).carrier :=
        C.coprodIn (altFam Abar Bbar) ⟨[true], isAlt_single true⟩
      have hB :
          C.comp B.mul (C.tensorHom iB B.unitMap) =
            C.comp iB (C.rightUnitor Bbar.carrier).hom := by
        have ht : C.tensorHom iB B.unitMap =
            C.comp (C.tensorHom (C.id B.carrier) B.unitMap) (C.tensorHom iB (C.id C.unit)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [ht, ← C.comp_assoc, B.mul_unit, C.rightUnitor_nat]
      have hP :
          C.comp (altAlg Abar Bbar).mul (C.tensorHom jB (altAlg Abar Bbar).unitMap) =
            C.comp jB (C.rightUnitor Bbar.carrier).hom := by
        have ht : C.tensorHom jB (altAlg Abar Bbar).unitMap =
            C.comp (C.tensorHom (C.id (altAlg Abar Bbar).carrier) (altAlg Abar Bbar).unitMap)
              (C.tensorHom jB (C.id C.unit)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [ht, ← C.comp_assoc, (altAlg Abar Bbar).mul_unit, C.rightUnitor_nat]
      change C.comp (C.comp desc eB.inv) (C.comp B.mul (C.tensorHom iB B.unitMap)) =
        C.comp (altAlg Abar Bbar).mul (C.tensorHom jB (altAlg Abar Bbar).unitMap)
      rw [hB, hP, ← C.comp_assoc]
      change C.comp (C.comp (C.comp desc eB.inv) (C.comp eB.hom (C.coprodIn FB true)))
          (C.rightUnitor Bbar.carrier).hom = _
      rw [C.comp_assoc desc, ← C.comp_assoc eB.inv, eB.hom_inv, C.id_comp, C.coprodDesc_in]
    · rw [heB_mul, C.coprodDesc_in, ← C.comp_assoc, C.comp_assoc desc,
        ← C.comp_assoc eB.inv, eB.hom_inv, C.id_comp, C.coprodDesc_in]; dsimp only
      exact (coprodTensorDesc_in (altFam Abar Bbar) (altFam Abar Bbar)
        (fun u v => C.comp (C.coprodIn (altFam Abar Bbar) (mulWord u v)) (mulMorph Abar Bbar u.1 v.1))
        ⟨[true], isAlt_single true⟩ ⟨[true], isAlt_single true⟩).symm

/-- Word evaluation morphism `T(w) → R` induced by non-unital algebra maps `fBar : Ā → R`, `gBar : B̄ → R`. -/
def evalLetter {R : AssocAlg C.toMonoidalCat}
    (fBar : C.Hom Abar.carrier R.carrier) (gBar : C.Hom Bbar.carrier R.carrier) (b : Bool) :
    C.Hom (letterObj Abar Bbar b) R.carrier :=
  match b with
  | false => fBar
  | true => gBar

def evalWord {R : AssocAlg C.toMonoidalCat}
    (fBar : C.Hom Abar.carrier R.carrier) (gBar : C.Hom Bbar.carrier R.carrier) :
    ∀ w : List Bool, C.Hom (T Abar Bbar w) R.carrier
  | [] => R.unitMap
  | [b] => evalLetter Abar Bbar fBar gBar b
  | b :: c :: r =>
      C.comp R.mul
        (C.tensorHom (evalLetter Abar Bbar fBar gBar b) (evalWord fBar gBar (c :: r)))

lemma evalWord_cons_of_ne_nil {R : AssocAlg C.toMonoidalCat}
    (fBar : C.Hom Abar.carrier R.carrier) (gBar : C.Hom Bbar.carrier R.carrier)
    (a : Bool) {w : List Bool} (hw : w ≠ []) :
    C.comp (evalWord Abar Bbar fBar gBar (a :: w))
      (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hw).symm) =
    C.comp R.mul
      (C.tensorHom (evalLetter Abar Bbar fBar gBar a) (evalWord Abar Bbar fBar gBar w)) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons _ _ => exact C.comp_id _

lemma evalWord_mul {R : AssocAlg C.toMonoidalCat}
    (fBar : C.Hom Abar.carrier R.carrier) (gBar : C.Hom Bbar.carrier R.carrier)
    (hfBar : C.comp R.mul (C.tensorHom fBar fBar) = C.comp fBar Abar.mul)
    (hgBar : C.comp R.mul (C.tensorHom gBar gBar) = C.comp gBar Bbar.mul)
    (w₁ w₂ : List Bool) :
    C.comp (evalWord Abar Bbar fBar gBar (mulWordList w₁ w₂)) (mulMorph Abar Bbar w₁ w₂) =
      C.comp R.mul
        (C.tensorHom (evalWord Abar Bbar fBar gBar w₁) (evalWord Abar Bbar fBar gBar w₂)) := by
  match w₁ with
  | [] =>
    change C.comp (evalWord Abar Bbar fBar gBar w₂) (C.leftUnitor (T Abar Bbar w₂)).hom =
      C.comp R.mul (C.tensorHom R.unitMap (evalWord Abar Bbar fBar gBar w₂))
    rw [← C.comp_id R.unitMap, ← C.id_comp (evalWord Abar Bbar fBar gBar w₂),
      C.tensor_comp, ← C.comp_assoc, R.unit_mul, C.leftUnitor_nat, C.id_comp]
  | [a] =>
    cases w₂ with
    | nil =>
      change C.comp (evalLetter Abar Bbar fBar gBar a) (C.rightUnitor (letterObj Abar Bbar a)).hom =
        C.comp R.mul (C.tensorHom (evalLetter Abar Bbar fBar gBar a) R.unitMap)
      rw [← C.id_comp (evalLetter Abar Bbar fBar gBar a), ← C.comp_id R.unitMap,
        C.tensor_comp, ← C.comp_assoc, R.mul_unit, C.rightUnitor_nat, C.id_comp]
    | cons b r =>
      cases r with
      | nil =>
        cases a <;> cases b
        · exact hfBar.symm
        · exact C.comp_id _
        · exact C.comp_id _
        · exact hgBar.symm
      | cons c r' =>
        cases a <;> cases b
        · let e := evalWord Abar Bbar fBar gBar (c :: r')
          change C.comp (C.comp R.mul (C.tensorHom fBar e))
              (C.comp (C.tensorHom Abar.mul (C.id (T Abar Bbar (c :: r'))))
                (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r'))).inv) =
            C.comp R.mul (C.tensorHom fBar (C.comp R.mul (C.tensorHom fBar e)))
          calc
            C.comp (C.comp R.mul (C.tensorHom fBar e))
                (C.comp (C.tensorHom Abar.mul (C.id (T Abar Bbar (c :: r'))))
                  (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r'))).inv)
              = C.comp R.mul
                  (C.comp (C.tensorHom (C.comp fBar Abar.mul) e)
                    (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r'))).inv) := by
                rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom fBar e), ← C.tensor_comp, C.comp_id]
            _ = C.comp R.mul
                  (C.comp (C.tensorHom (C.comp R.mul (C.tensorHom fBar fBar)) e)
                    (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r'))).inv) := by
                rw [← hfBar]
            _ = C.comp (C.comp R.mul (C.tensorHom R.mul (C.id R.carrier)))
                  (C.comp (C.tensorHom (C.tensorHom fBar fBar) e)
                    (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r'))).inv) := by
                rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom R.mul (C.id R.carrier)),
                  ← C.tensor_comp, C.id_comp]
            _ = C.comp R.mul
                  (C.comp (C.tensorHom (C.id R.carrier) R.mul)
                    (C.comp (C.assoc R.carrier R.carrier R.carrier).hom
                      (C.comp (C.tensorHom (C.tensorHom fBar fBar) e)
                        (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r'))).inv))) := by
                rw [R.mul_assoc]; simp only [C.comp_assoc]
            _ = C.comp R.mul
                  (C.comp (C.tensorHom (C.id R.carrier) R.mul)
                    (C.tensorHom fBar (C.tensorHom fBar e))) := by
                rw [← C.comp_assoc (C.assoc R.carrier R.carrier R.carrier).hom,
                  C.assoc_nat fBar fBar e, C.comp_assoc,
                  (C.assoc Abar.carrier Abar.carrier (T Abar Bbar (c :: r'))).inv_hom, C.comp_id]
            _ = C.comp R.mul (C.tensorHom fBar (C.comp R.mul (C.tensorHom fBar e))) := by
                rw [← C.tensor_comp, C.id_comp]
        · exact C.comp_id _
        · exact C.comp_id _
        · let e := evalWord Abar Bbar fBar gBar (c :: r')
          change C.comp (C.comp R.mul (C.tensorHom gBar e))
              (C.comp (C.tensorHom Bbar.mul (C.id (T Abar Bbar (c :: r'))))
                (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r'))).inv) =
            C.comp R.mul (C.tensorHom gBar (C.comp R.mul (C.tensorHom gBar e)))
          calc
            C.comp (C.comp R.mul (C.tensorHom gBar e))
                (C.comp (C.tensorHom Bbar.mul (C.id (T Abar Bbar (c :: r'))))
                  (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r'))).inv)
              = C.comp R.mul
                  (C.comp (C.tensorHom (C.comp gBar Bbar.mul) e)
                    (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r'))).inv) := by
                rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom gBar e), ← C.tensor_comp, C.comp_id]
            _ = C.comp R.mul
                  (C.comp (C.tensorHom (C.comp R.mul (C.tensorHom gBar gBar)) e)
                    (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r'))).inv) := by
                rw [← hgBar]
            _ = C.comp (C.comp R.mul (C.tensorHom R.mul (C.id R.carrier)))
                  (C.comp (C.tensorHom (C.tensorHom gBar gBar) e)
                    (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r'))).inv) := by
                rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom R.mul (C.id R.carrier)),
                  ← C.tensor_comp, C.id_comp]
            _ = C.comp R.mul
                  (C.comp (C.tensorHom (C.id R.carrier) R.mul)
                    (C.comp (C.assoc R.carrier R.carrier R.carrier).hom
                      (C.comp (C.tensorHom (C.tensorHom gBar gBar) e)
                        (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r'))).inv))) := by
                rw [R.mul_assoc]; simp only [C.comp_assoc]
            _ = C.comp R.mul
                  (C.comp (C.tensorHom (C.id R.carrier) R.mul)
                    (C.tensorHom gBar (C.tensorHom gBar e))) := by
                rw [← C.comp_assoc (C.assoc R.carrier R.carrier R.carrier).hom,
                  C.assoc_nat gBar gBar e, C.comp_assoc,
                  (C.assoc Bbar.carrier Bbar.carrier (T Abar Bbar (c :: r'))).inv_hom, C.comp_id]
            _ = C.comp R.mul (C.tensorHom gBar (C.comp R.mul (C.tensorHom gBar e))) := by
                rw [← C.tensor_comp, C.id_comp]
  | a :: b :: r =>
    have ih := evalWord_mul fBar gBar hfBar hgBar (b :: r) w₂
    have hne : mulWordList (b :: r) w₂ ≠ [] := mulWordList_ne_nil b r w₂
    let ea := evalLetter Abar Bbar fBar gBar a
    let e1 := evalWord Abar Bbar fBar gBar (b :: r)
    let e2 := evalWord Abar Bbar fBar gBar w₂
    calc
      C.comp (evalWord Abar Bbar fBar gBar (a :: mulWordList (b :: r) w₂))
          (C.comp (eqToHom (C := C.toCat) (T_cons_of_ne_nil Abar Bbar a hne).symm)
            (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (b :: r) w₂))
              (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar w₂)).hom))
        = C.comp (C.comp R.mul
            (C.tensorHom ea (evalWord Abar Bbar fBar gBar (mulWordList (b :: r) w₂))))
            (C.comp (C.tensorHom (C.id (letterObj Abar Bbar a)) (mulMorph Abar Bbar (b :: r) w₂))
              (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar w₂)).hom) := by
          rw [← C.comp_assoc, evalWord_cons_of_ne_nil Abar Bbar fBar gBar a hne]
      _ = C.comp R.mul
            (C.comp (C.tensorHom ea (C.comp R.mul (C.tensorHom e1 e2)))
              (C.assoc (letterObj Abar Bbar a) (T Abar Bbar (b :: r)) (T Abar Bbar w₂)).hom) := by
          rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom ea _), ← C.tensor_comp, C.comp_id, ih]
      _ = C.comp (C.comp R.mul
            (C.comp (C.tensorHom (C.id R.carrier) R.mul)
              (C.assoc R.carrier R.carrier R.carrier).hom))
            (C.tensorHom (C.tensorHom ea e1) e2) := by
          have hsplit :
              C.tensorHom ea (C.comp R.mul (C.tensorHom e1 e2)) =
                C.comp (C.tensorHom (C.id R.carrier) R.mul) (C.tensorHom ea (C.tensorHom e1 e2)) := by
            rw [← C.tensor_comp, C.id_comp]
          rw [hsplit, C.comp_assoc, ← C.assoc_nat ea e1 e2]
          simp only [C.comp_assoc]
      _ = C.comp (C.comp R.mul (C.tensorHom R.mul (C.id R.carrier)))
            (C.tensorHom (C.tensorHom ea e1) e2) := by
          rw [← R.mul_assoc]
      _ = C.comp R.mul (C.tensorHom (C.comp R.mul (C.tensorHom ea e1)) e2) := by
          rw [C.comp_assoc, ← C.tensor_comp, C.id_comp]

lemma assocAlgHom_ext {A B : AssocAlg C.toMonoidalCat} (h₁ h₂ : AssocAlgHom A B)
    (heq : h₁.hom = h₂.hom) : h₁ = h₂ := by
  cases h₁; cases h₂; cases heq; rfl

/-- Universal property of `altAlg Ā B̄` as the coproduct of `A` and `B` in `AssocAlg C`. -/
theorem altIsCoproduct {A B : AssocAlg C.toMonoidalCat}
    (eA : CatIso C.toCat (C.coprodObj Bool (fun b => if b then Abar.carrier else C.unit)) A.carrier)
    (heA_unit : C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) false) = A.unitMap)
    (heA_mul :
      C.comp A.mul
        (C.tensorHom
          (C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))
          (C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))) =
      C.comp (C.comp eA.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))
        Abar.mul)
    (eB : CatIso C.toCat (C.coprodObj Bool (fun b => if b then Bbar.carrier else C.unit)) B.carrier)
    (heB_unit : C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) false) = B.unitMap)
    (heB_mul :
      C.comp B.mul
        (C.tensorHom
          (C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) true))
          (C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) true))) =
      C.comp (C.comp eB.hom (C.coprodIn (fun b => if b then Bbar.carrier else C.unit) true))
        Bbar.mul) :
    IsAlgCoproduct A B (altAlg Abar Bbar)
      (altInl Abar Bbar eA heA_unit heA_mul)
      (altInr Abar Bbar eB heB_unit heB_mul) := by
  intro R f g
  let FA : Bool → C.Obj := fun b => if b then Abar.carrier else C.unit
  let FB : Bool → C.Obj := fun b => if b then Bbar.carrier else C.unit
  let iA := C.comp eA.hom (C.coprodIn FA true)
  let iB := C.comp eB.hom (C.coprodIn FB true)
  let fBar := C.comp f.hom iA
  let gBar := C.comp g.hom iB
  have hfBar : C.comp R.mul (C.tensorHom fBar fBar) = C.comp fBar Abar.mul := by
    calc
      C.comp R.mul (C.tensorHom (C.comp f.hom iA) (C.comp f.hom iA))
        = C.comp (C.comp R.mul (C.tensorHom f.hom f.hom)) (C.tensorHom iA iA) := by
          rw [C.tensor_comp, ← C.comp_assoc]
      _ = C.comp (C.comp f.hom A.mul) (C.tensorHom iA iA) := by rw [← f.map_mul]
      _ = C.comp f.hom (C.comp A.mul (C.tensorHom iA iA)) := C.comp_assoc _ _ _
      _ = C.comp f.hom (C.comp iA Abar.mul) := by rw [heA_mul]
      _ = C.comp fBar Abar.mul := (C.comp_assoc _ _ _).symm
  have hgBar : C.comp R.mul (C.tensorHom gBar gBar) = C.comp gBar Bbar.mul := by
    calc
      C.comp R.mul (C.tensorHom (C.comp g.hom iB) (C.comp g.hom iB))
        = C.comp (C.comp R.mul (C.tensorHom g.hom g.hom)) (C.tensorHom iB iB) := by
          rw [C.tensor_comp, ← C.comp_assoc]
      _ = C.comp (C.comp g.hom B.mul) (C.tensorHom iB iB) := by rw [← g.map_mul]
      _ = C.comp g.hom (C.comp B.mul (C.tensorHom iB iB)) := C.comp_assoc _ _ _
      _ = C.comp g.hom (C.comp iB Bbar.mul) := by rw [heB_mul]
      _ = C.comp gBar Bbar.mul := (C.comp_assoc _ _ _).symm
  let h : AssocAlgHom (altAlg Abar Bbar) R :=
    { hom := C.coprodDesc (F := altFam Abar Bbar) (fun w => evalWord Abar Bbar fBar gBar w.1)
      map_unit := C.coprodDesc_in _ (⟨[], trivial⟩ : AltWord)
      map_mul := by
        dsimp only [altAlg, altCoprodObj]
        apply coprodTensor_uniq (altFam Abar Bbar) (altFam Abar Bbar)
        intro w₁ w₂
        rw [C.comp_assoc, coprodTensorDesc_in]
        dsimp only [altFam, mulWord]
        rw [← C.comp_assoc, C.coprodDesc_in,
          C.comp_assoc, ← C.tensor_comp, C.coprodDesc_in, C.coprodDesc_in]
        exact evalWord_mul Abar Bbar fBar gBar hfBar hgBar w₁.1 w₂.1 }
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · apply iso_cancel_right eA
    apply C.coprodDesc_uniq
    intro b
    rw [C.comp_assoc, C.comp_assoc]
    change C.comp h.hom (C.comp (C.comp (C.coprodDesc _) eA.inv) (C.comp eA.hom (C.coprodIn FA b))) = _
    rw [C.comp_assoc (C.coprodDesc _), ← C.comp_assoc eA.inv, eA.hom_inv, C.id_comp, C.coprodDesc_in]
    cases b
    · dsimp only
      rw [C.comp_assoc, heA_unit, h.map_unit, f.map_unit]
    · dsimp only
      rw [C.comp_assoc]
      exact C.coprodDesc_in _ (⟨[false], isAlt_single false⟩ : AltWord)
  · apply iso_cancel_right eB
    apply C.coprodDesc_uniq
    intro b
    rw [C.comp_assoc, C.comp_assoc]
    change C.comp h.hom (C.comp (C.comp (C.coprodDesc _) eB.inv) (C.comp eB.hom (C.coprodIn FB b))) = _
    rw [C.comp_assoc (C.coprodDesc _), ← C.comp_assoc eB.inv, eB.hom_inv, C.id_comp, C.coprodDesc_in]
    cases b
    · dsimp only
      rw [C.comp_assoc, heB_unit, h.map_unit, g.map_unit]
    · dsimp only
      rw [C.comp_assoc]
      exact C.coprodDesc_in _ (⟨[true], isAlt_single true⟩ : AltWord)
  · intro h' hh'f hh'g
    apply assocAlgHom_ext
    apply C.coprodDesc_uniq
    intro w
    change C.comp h'.hom (C.coprodIn (altFam Abar Bbar) w) =
      C.comp (C.coprodDesc (F := altFam Abar Bbar) (fun u => evalWord Abar Bbar fBar gBar u.1))
        (C.coprodIn (altFam Abar Bbar) w)
    rw [C.coprodDesc_in]
    rcases w with ⟨wl, hwl⟩
    have hsingle : ∀ a : Bool,
        C.comp h'.hom (C.coprodIn (altFam Abar Bbar) ⟨[a], isAlt_single a⟩) =
          evalLetter Abar Bbar fBar gBar a := by
      intro a
      cases a
      · have h1 : C.comp (altInl Abar Bbar eA heA_unit heA_mul).hom iA =
            C.coprodIn (altFam Abar Bbar) ⟨[false], isAlt_single false⟩ := by
          change C.comp (C.comp (C.coprodDesc _) eA.inv) (C.comp eA.hom (C.coprodIn FA true)) = _
          rw [C.comp_assoc (C.coprodDesc _), ← C.comp_assoc eA.inv, eA.hom_inv,
            C.id_comp, C.coprodDesc_in]
        rw [← h1]
        change C.comp h'.hom (C.comp (altInl Abar Bbar eA heA_unit heA_mul).hom iA) = fBar
        rw [← C.comp_assoc, hh'f]
      · have h1 : C.comp (altInr Abar Bbar eB heB_unit heB_mul).hom iB =
            C.coprodIn (altFam Abar Bbar) ⟨[true], isAlt_single true⟩ := by
          change C.comp (C.comp (C.coprodDesc _) eB.inv) (C.comp eB.hom (C.coprodIn FB true)) = _
          rw [C.comp_assoc (C.coprodDesc _), ← C.comp_assoc eB.inv, eB.hom_inv,
            C.id_comp, C.coprodDesc_in]
        rw [← h1]
        change C.comp h'.hom (C.comp (altInr Abar Bbar eB heB_unit heB_mul).hom iB) = gBar
        rw [← C.comp_assoc, hh'g]
    let rec hrec : ∀ (l : List Bool) (hl : IsAlt l),
        C.comp h'.hom (C.coprodIn (altFam Abar Bbar) ⟨l, hl⟩) =
          evalWord Abar Bbar fBar gBar l
      | [], _ => h'.map_unit
      | [a], _ => hsingle a
      | a :: b :: r, hl => by
        have hab : a ≠ b := hl.1
        have hbr : IsAlt (b :: r) := hl.2
        have ih := hrec (b :: r) hbr
        have hmul_in :
            C.coprodIn (altFam Abar Bbar) ⟨a :: b :: r, hl⟩ =
              C.comp (altAlg Abar Bbar).mul
                (C.tensorHom
                  (C.coprodIn (altFam Abar Bbar) ⟨[a], isAlt_single a⟩)
                  (C.coprodIn (altFam Abar Bbar) ⟨b :: r, hbr⟩)) := by
          have hStep :=
            coprodTensorDesc_in (altFam Abar Bbar) (altFam Abar Bbar)
              (fun u v => C.comp (C.coprodIn (altFam Abar Bbar) (mulWord u v))
                (mulMorph Abar Bbar u.1 v.1))
              ⟨[a], isAlt_single a⟩ ⟨b :: r, hbr⟩
          cases a <;> cases b
          · exact absurd rfl hab
          · cases r with
            | nil =>
              exact (C.comp_id (C.coprodIn (altFam Abar Bbar) ⟨[false, true], hl⟩)).symm.trans hStep.symm
            | cons c t =>
              exact (C.comp_id (C.coprodIn (altFam Abar Bbar) ⟨false :: true :: c :: t, hl⟩)).symm.trans hStep.symm
          · cases r with
            | nil =>
              exact (C.comp_id (C.coprodIn (altFam Abar Bbar) ⟨[true, false], hl⟩)).symm.trans hStep.symm
            | cons c t =>
              exact (C.comp_id (C.coprodIn (altFam Abar Bbar) ⟨true :: false :: c :: t, hl⟩)).symm.trans hStep.symm
          · exact absurd rfl hab
        rw [hmul_in]
        let k₁ : C.Hom (letterObj Abar Bbar a) (altAlg Abar Bbar).carrier :=
          C.coprodIn (altFam Abar Bbar) ⟨[a], isAlt_single a⟩
        let k₂ : C.Hom (T Abar Bbar (b :: r)) (altAlg Abar Bbar).carrier :=
          C.coprodIn (altFam Abar Bbar) ⟨b :: r, hbr⟩
        change C.comp h'.hom (C.comp (altAlg Abar Bbar).mul (C.tensorHom k₁ k₂)) =
          C.comp R.mul (C.tensorHom (evalLetter Abar Bbar fBar gBar a)
            (evalWord Abar Bbar fBar gBar (b :: r)))
        rw [← C.comp_assoc, h'.map_mul, C.comp_assoc, ← C.tensor_comp]
        exact congrArg (C.comp R.mul) (congr (congrArg C.tensorHom (hsingle a)) ih)
    exact hrec wl hwl

theorem part1 :
    ∀ (C : DistMonoidalCat) (Abar Bbar : NonUnitalAlg C.toMonoidalCat)
      (A B : AssocAlg C.toMonoidalCat),
      IsAugmentedUnitalization Abar A →
      IsAugmentedUnitalization Bbar B →
      ∃ (P : AssocAlg C.toMonoidalCat)
        (inl : AssocAlgHom A P) (inr : AssocAlgHom B P),
        P.carrier = altCoprodObj C Abar.carrier Bbar.carrier ∧
        IsAlgCoproduct A B P inl inr := by
  intro C Abar Bbar A B hA hB
  rcases hA with ⟨eA, heA_unit, heA_mul⟩
  rcases hB with ⟨eB, heB_unit, heB_mul⟩
  exact ⟨altAlg Abar Bbar,
    altInl Abar Bbar eA heA_unit heA_mul,
    altInr Abar Bbar eB heB_unit heB_mul,
    rfl,
    altIsCoproduct Abar Bbar eA heA_unit heA_mul eB heB_unit heB_mul⟩

end AltCoprodAlg

section SetObstruction

/-- Trivial non-unital algebra on `PUnit` in `setDistMonoidalCat`. -/
def unitNonUnitalAlg : NonUnitalAlg setDistMonoidalCat.toMonoidalCat where
  carrier := PUnit
  mul _ := PUnit.unit
  mul_assoc := rfl

/-- Two-element unital associative algebra `Bool` (unit `false`, multiplication `or`) in `setDistMonoidalCat`. -/
def boolAssocAlg : AssocAlg setDistMonoidalCat.toMonoidalCat where
  carrier := Bool
  unitMap _ := false
  mul p := p.1 || p.2
  mul_assoc := by
    funext p
    rcases p with ⟨⟨a, b⟩, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  unit_mul := by
    funext p
    rcases p with ⟨⟨⟩, b⟩
    cases b <;> rfl
  mul_unit := by
    funext p
    rcases p with ⟨a, ⟨⟩⟩
    cases a <;> rfl

lemma boolIsAug : IsAugmentedUnitalization unitNonUnitalAlg boolAssocAlg := by
  refine ⟨{ hom := fun p => p.1
            inv := fun b =>
              match b with
              | false => ⟨false, PUnit.unit⟩
              | true => ⟨true, PUnit.unit⟩
            hom_inv := by
              funext p
              rcases p with ⟨b, x⟩
              cases b <;> cases x <;> rfl
            inv_hom := by
              funext b
              cases b <;> rfl }, rfl, rfl⟩

/-- Alternating word of length `n` starting with `b` (when `n > 0`). -/
def altListFrom : Nat → Bool → List Bool
  | 0, _ => []
  | n + 1, b => b :: altListFrom n (!b)

lemma altListFrom_length (n : Nat) (b : Bool) : (altListFrom n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (!b))

lemma altListFrom_isAlt (n : Nat) (b : Bool) : IsAlt (altListFrom n b) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ m =>
      have hne : b ≠ !b := by cases b <;> decide
      exact ⟨hne, ih (!b)⟩

/-- Canonical inhabitant of `altTensorObj PUnit PUnit w`. -/
def unitElemOfWord : ∀ w : List Bool,
    altTensorObj (C := setDistMonoidalCat.toMonoidalCat) PUnit PUnit w
  | [] => PUnit.unit
  | [false] => PUnit.unit
  | [true] => PUnit.unit
  | false :: c :: r => (PUnit.unit, unitElemOfWord (c :: r))
  | true :: c :: r => (PUnit.unit, unitElemOfWord (c :: r))

/-- Explicit 5-point pigeonhole on `Bool × Bool`: no function `Nat → Bool × Bool` is injective. -/
lemma no_inj_nat_bool_prod :
    ¬ ∃ g : Nat → Bool × Bool, Function.Injective g := by
  rintro ⟨g, hg⟩
  have h01 : g 0 ≠ g 1 := fun h => by have := hg h; cases this
  have h02 : g 0 ≠ g 2 := fun h => by have := hg h; cases this
  have h03 : g 0 ≠ g 3 := fun h => by have := hg h; cases this
  have h04 : g 0 ≠ g 4 := fun h => by have := hg h; cases this
  have h12 : g 1 ≠ g 2 := fun h => by have := hg h; cases this
  have h13 : g 1 ≠ g 3 := fun h => by have := hg h; cases this
  have h14 : g 1 ≠ g 4 := fun h => by have := hg h; cases this
  have h23 : g 2 ≠ g 3 := fun h => by have := hg h; cases this
  have h24 : g 2 ≠ g 4 := fun h => by have := hg h; cases this
  have h34 : g 3 ≠ g 4 := fun h => by have := hg h; cases this
  rcases h0 : g 0 with ⟨a0, b0⟩
  rcases h1 : g 1 with ⟨a1, b1⟩
  rcases h2 : g 2 with ⟨a2, b2⟩
  rcases h3 : g 3 with ⟨a3, b3⟩
  rcases h4 : g 4 with ⟨a4, b4⟩
  rw [h0, h1] at h01
  rw [h0, h2] at h02
  rw [h0, h3] at h03
  rw [h0, h4] at h04
  rw [h1, h2] at h12
  rw [h1, h3] at h13
  rw [h1, h4] at h14
  rw [h2, h3] at h23
  rw [h2, h4] at h24
  rw [h3, h4] at h34
  cases a0 <;> cases b0 <;>
  cases a1 <;> cases b1 <;>
  cases a2 <;> cases b2 <;>
  cases a3 <;> cases b3 <;>
  cases a4 <;> cases b4 <;>
  first
  | exact h01 rfl | exact h02 rfl | exact h03 rfl | exact h04 rfl
  | exact h12 rfl | exact h13 rfl | exact h14 rfl
  | exact h23 rfl | exact h24 rfl | exact h34 rfl

theorem part2 :
    ∃ (Abar Bbar : NonUnitalAlg setDistMonoidalCat.toMonoidalCat)
      (A B P : AssocAlg setDistMonoidalCat.toMonoidalCat)
      (inl : AssocAlgHom A P) (inr : AssocAlgHom B P),
      IsAugmentedUnitalization Abar A ∧
      IsAugmentedUnitalization Bbar B ∧
      IsAlgCoproduct A B P inl inr ∧
      (∃ f : Nat → P.carrier, Function.Injective f) ∧
      (¬ ∃ g : Nat → setDistMonoidalCat.tensorObj A.carrier B.carrier, Function.Injective g) ∧
      (CatIso setDistMonoidalCat.toCat P.carrier
        (setDistMonoidalCat.tensorObj A.carrier B.carrier) → False) := by
  rcases part1 setDistMonoidalCat unitNonUnitalAlg unitNonUnitalAlg boolAssocAlg boolAssocAlg
      boolIsAug boolIsAug with ⟨P, inl, inr, hPcar, hPcop⟩
  have hInj : ∃ f : Nat → P.carrier, Function.Injective f := by
    rw [hPcar]
    refine ⟨fun n => ⟨⟨altListFrom n false, altListFrom_isAlt n false⟩,
      unitElemOfWord (altListFrom n false)⟩, ?_⟩
    intro m n hmn
    have hw : altListFrom m false = altListFrom n false :=
      congrArg (fun p : altCoprodObj setDistMonoidalCat PUnit PUnit => p.1.1) hmn
    have hlen := congrArg List.length hw
    rw [altListFrom_length, altListFrom_length] at hlen
    exact hlen
  refine ⟨unitNonUnitalAlg, unitNonUnitalAlg, boolAssocAlg, boolAssocAlg, P, inl, inr,
    boolIsAug, boolIsAug, hPcop, hInj, no_inj_nat_bool_prod, ?_⟩
  intro e
  rcases hInj with ⟨f, hf⟩
  apply no_inj_nat_bool_prod
  refine ⟨fun n => e.hom (f n), ?_⟩
  intro m n hmn
  apply hf
  have h1 := congrArg e.inv hmn
  have hm : e.inv (e.hom (f m)) = f m := congrFun e.hom_inv (f m)
  have hn : e.inv (e.hom (f n)) = f n := congrFun e.hom_inv (f n)
  rw [hm, hn] at h1
  exact h1

end SetObstruction

end OMA.P_mo_431143

theorem OMA.solution : type_of% @OMA.S_mo_431143.main :=
  ⟨OMA.P_mo_431143.part1, OMA.P_mo_431143.part2⟩
