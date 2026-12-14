import OMAStatements.S_mo_436694

namespace OMA.P_mo_436694

open OMA.S_mo_436694

universe u

/-!
## Section 1: Symmetric Monoidal & Enriched Category Calculus
-/

private theorem iso_comp_cancel_left {V : SmallCat.{u}} {A B C : V.Obj}
    (e : CatIso V A B) {f g : V.Hom C A} (h : V.comp e.hom f = V.comp e.hom g) : f = g := by
  have h1 := congrArg (V.comp e.inv) h
  rw [← V.comp_assoc, ← V.comp_assoc, e.inv_hom, V.id_comp, V.id_comp] at h1
  exact h1

private theorem iso_comp_cancel_right {V : SmallCat.{u}} {A B C : V.Obj}
    (e : CatIso V A B) {f g : V.Hom B C} (h : V.comp f e.hom = V.comp g e.hom) : f = g := by
  have h1 := congrArg (fun k => V.comp k e.inv) h
  rw [V.comp_assoc, V.comp_assoc, e.hom_inv, V.comp_id, V.comp_id] at h1
  exact h1

private theorem leftUnitor_inv_nat (V : SymMonCat.{u}) {A A' : V.Obj} (f : V.Hom A A') :
    V.comp (V.leftUnitor A').inv f = V.comp (V.tensorMap (V.id V.unitObj) f) (V.leftUnitor A).inv := by
  apply iso_comp_cancel_left (V.leftUnitor A')
  rw [← V.comp_assoc, (V.leftUnitor A').hom_inv, V.id_comp]
  rw [← V.comp_assoc, V.leftUnitor_nat, V.comp_assoc, (V.leftUnitor A).hom_inv, V.comp_id]

private theorem rightUnitor_inv_nat (V : SymMonCat.{u}) {A A' : V.Obj} (f : V.Hom A A') :
    V.comp (V.rightUnitor A').inv f = V.comp (V.tensorMap f (V.id V.unitObj)) (V.rightUnitor A).inv := by
  apply iso_comp_cancel_left (V.rightUnitor A')
  rw [← V.comp_assoc, (V.rightUnitor A').hom_inv, V.id_comp]
  rw [← V.comp_assoc, V.rightUnitor_nat, V.comp_assoc, (V.rightUnitor A).hom_inv, V.comp_id]

private theorem assoc_inv_nat (V : SymMonCat.{u}) {A A' B B' C C' : V.Obj}
    (f : V.Hom A A') (g : V.Hom B B') (h : V.Hom C C') :
    V.comp (V.assoc A' B' C').inv (V.tensorMap f (V.tensorMap g h)) =
    V.comp (V.tensorMap (V.tensorMap f g) h) (V.assoc A B C).inv := by
  apply iso_comp_cancel_left (V.assoc A' B' C')
  rw [← V.comp_assoc, (V.assoc A' B' C').hom_inv, V.id_comp]
  rw [← V.comp_assoc, V.assoc_nat, V.comp_assoc, (V.assoc A B C).hom_inv, V.comp_id]

private theorem tensorMap_cancel_left_unit (V : SymMonCat.{u}) {A B : V.Obj}
    {f g : V.Hom A B} (h : V.tensorMap (V.id V.unitObj) f = V.tensorMap (V.id V.unitObj) g) :
    f = g := by
  have h1 := congrArg (fun k => V.comp (V.leftUnitor B).hom k) h
  rw [V.leftUnitor_nat, V.leftUnitor_nat] at h1
  exact iso_comp_cancel_right (V.leftUnitor A) h1

private theorem tensorMap_cancel_right_unit (V : SymMonCat.{u}) {A B : V.Obj}
    {f g : V.Hom A B} (h : V.tensorMap f (V.id V.unitObj) = V.tensorMap g (V.id V.unitObj)) :
    f = g := by
  have h1 := congrArg (fun k => V.comp (V.rightUnitor B).hom k) h
  rw [V.rightUnitor_nat, V.rightUnitor_nat] at h1
  exact iso_comp_cancel_right (V.rightUnitor A) h1

/-- Kelly's lemma: `λ_{A ⊗ B} ∘ α_{I, A, B} = λ_A ⊗ id_B`. -/
private theorem leftUnitor_tensor (V : SymMonCat.{u}) (A B : V.Obj) :
    V.comp (V.leftUnitor (V.tensorObj A B)).hom (V.assoc V.unitObj A B).hom =
    V.tensorMap (V.leftUnitor A).hom (V.id B) := by
  apply tensorMap_cancel_left_unit V
  have hpent := V.pentagon V.unitObj V.unitObj A B
  have htri1 := V.triangle V.unitObj A
  have htri2 := V.triangle V.unitObj (V.tensorObj A B)
  have step1 :
      V.comp (V.tensorMap (V.id V.unitObj) (V.comp (V.leftUnitor (V.tensorObj A B)).hom (V.assoc V.unitObj A B).hom))
        (V.comp (V.assoc V.unitObj (V.tensorObj V.unitObj A) B).hom (V.tensorMap (V.assoc V.unitObj V.unitObj A).hom (V.id B))) =
      V.comp (V.tensorMap (V.id V.unitObj) (V.tensorMap (V.leftUnitor A).hom (V.id B)))
        (V.comp (V.assoc V.unitObj (V.tensorObj V.unitObj A) B).hom (V.tensorMap (V.assoc V.unitObj V.unitObj A).hom (V.id B))) := by
    have lhs_eq :
        V.comp (V.tensorMap (V.id V.unitObj) (V.comp (V.leftUnitor (V.tensorObj A B)).hom (V.assoc V.unitObj A B).hom))
          (V.comp (V.assoc V.unitObj (V.tensorObj V.unitObj A) B).hom (V.tensorMap (V.assoc V.unitObj V.unitObj A).hom (V.id B))) =
        V.comp (V.tensorMap (V.rightUnitor V.unitObj).hom (V.id (V.tensorObj A B))) (V.assoc (V.tensorObj V.unitObj V.unitObj) A B).hom := by
      rw [← V.id_comp (V.id V.unitObj), V.tensor_comp, V.comp_assoc, hpent]
      rw [← V.comp_assoc, htri2]
    have rhs_eq :
        V.comp (V.tensorMap (V.id V.unitObj) (V.tensorMap (V.leftUnitor A).hom (V.id B)))
          (V.comp (V.assoc V.unitObj (V.tensorObj V.unitObj A) B).hom (V.tensorMap (V.assoc V.unitObj V.unitObj A).hom (V.id B))) =
        V.comp (V.tensorMap (V.rightUnitor V.unitObj).hom (V.id (V.tensorObj A B))) (V.assoc (V.tensorObj V.unitObj V.unitObj) A B).hom := by
      rw [← V.comp_assoc, ← V.assoc_nat (V.id V.unitObj) (V.leftUnitor A).hom (V.id B)]
      rw [V.comp_assoc, ← V.tensor_comp, V.id_comp, htri1]
      rw [V.assoc_nat (V.rightUnitor V.unitObj).hom (V.id A) (V.id B)]
      rw [V.tensor_id]
    rw [lhs_eq, rhs_eq]
  rw [← V.comp_assoc, ← V.comp_assoc] at step1
  have step2 :
      V.comp (V.tensorMap (V.id V.unitObj) (V.comp (V.leftUnitor (V.tensorObj A B)).hom (V.assoc V.unitObj A B).hom))
        (V.assoc V.unitObj (V.tensorObj V.unitObj A) B).hom =
      V.comp (V.tensorMap (V.id V.unitObj) (V.tensorMap (V.leftUnitor A).hom (V.id B)))
        (V.assoc V.unitObj (V.tensorObj V.unitObj A) B).hom := by
    have h := congrArg (fun k => V.comp k (V.tensorMap (V.assoc V.unitObj V.unitObj A).inv (V.id B))) step1
    rw [V.comp_assoc, ← V.tensor_comp, (V.assoc V.unitObj V.unitObj A).hom_inv, V.id_comp, V.tensor_id, V.comp_id] at h
    rw [V.comp_assoc, ← V.tensor_comp, (V.assoc V.unitObj V.unitObj A).hom_inv, V.id_comp, V.tensor_id, V.comp_id] at h
    exact h
  exact iso_comp_cancel_right (V.assoc V.unitObj (V.tensorObj V.unitObj A) B) step2

/-- Kelly's lemma: `λ_I = ρ_I` in every monoidal category. -/
private theorem leftUnitor_unit_eq_rightUnitor_unit (V : SymMonCat.{u}) :
    (V.leftUnitor V.unitObj).hom = (V.rightUnitor V.unitObj).hom := by
  apply tensorMap_cancel_right_unit V
  have h1 := leftUnitor_tensor V V.unitObj V.unitObj
  have h2 := V.triangle V.unitObj V.unitObj
  have h4 : V.comp (V.leftUnitor V.unitObj).hom (V.leftUnitor (V.tensorObj V.unitObj V.unitObj)).hom =
      V.comp (V.leftUnitor V.unitObj).hom (V.tensorMap (V.id V.unitObj) (V.leftUnitor V.unitObj).hom) := by
    rw [V.leftUnitor_nat]
  have h5 := iso_comp_cancel_left (V.leftUnitor V.unitObj) h4
  rw [← h1, h5, h2]

/-- Kelly's lemma: `(id_A ⊗ ρ_B) ∘ α_{A, B, I} = ρ_{A ⊗ B}`. -/
private theorem rightUnitor_tensor (V : SymMonCat.{u}) (A B : V.Obj) :
    V.comp (V.tensorMap (V.id A) (V.rightUnitor B).hom) (V.assoc A B V.unitObj).hom =
    (V.rightUnitor (V.tensorObj A B)).hom := by
  apply tensorMap_cancel_right_unit V
  apply iso_comp_cancel_left (V.assoc A B V.unitObj)
  have hpent := V.pentagon A B V.unitObj V.unitObj
  have htri1 := V.triangle B V.unitObj
  have htri2 := V.triangle (V.tensorObj A B) V.unitObj
  have lhs_eq :
      V.comp (V.assoc A B V.unitObj).hom
        (V.tensorMap (V.comp (V.tensorMap (V.id A) (V.rightUnitor B).hom) (V.assoc A B V.unitObj).hom) (V.id V.unitObj)) =
      V.comp (V.tensorMap (V.id A) (V.tensorMap (V.id B) (V.leftUnitor V.unitObj).hom))
        (V.comp (V.assoc A B (V.tensorObj V.unitObj V.unitObj)).hom (V.assoc (V.tensorObj A B) V.unitObj V.unitObj).hom) := by
    rw [← V.id_comp (V.id V.unitObj), V.tensor_comp, ← V.comp_assoc]
    rw [V.assoc_nat (V.id A) (V.rightUnitor B).hom (V.id V.unitObj)]
    rw [← htri1, ← V.id_comp (V.id A), V.tensor_comp]
    rw [V.comp_assoc, V.comp_assoc, hpent, V.id_comp]
  have rhs_eq :
      V.comp (V.assoc A B V.unitObj).hom
        (V.tensorMap (V.rightUnitor (V.tensorObj A B)).hom (V.id V.unitObj)) =
      V.comp (V.tensorMap (V.id A) (V.tensorMap (V.id B) (V.leftUnitor V.unitObj).hom))
        (V.comp (V.assoc A B (V.tensorObj V.unitObj V.unitObj)).hom (V.assoc (V.tensorObj A B) V.unitObj V.unitObj).hom) := by
    rw [← htri2, ← V.comp_assoc, ← V.tensor_id A B, V.assoc_nat (V.id A) (V.id B) (V.leftUnitor V.unitObj).hom]
    rw [V.comp_assoc]
  rw [lhs_eq, rhs_eq]

private theorem leftUnitor_tensor_inv (V : SymMonCat.{u}) (A B : V.Obj) :
    V.comp (V.assoc V.unitObj A B).inv (V.leftUnitor (V.tensorObj A B)).inv =
    V.tensorMap (V.leftUnitor A).inv (V.id B) := by
  apply iso_comp_cancel_left (V.assoc V.unitObj A B)
  rw [← V.comp_assoc, (V.assoc V.unitObj A B).hom_inv, V.id_comp]
  apply iso_comp_cancel_left (V.leftUnitor (V.tensorObj A B))
  rw [(V.leftUnitor (V.tensorObj A B)).hom_inv]
  rw [← V.comp_assoc, leftUnitor_tensor V A B, ← V.tensor_comp, (V.leftUnitor A).hom_inv, V.id_comp, V.tensor_id]

private theorem postComp_id {V : SymMonCat.{u}} (C : VCat V) (X Y : C.Obj) :
    @postComp V C X Y Y (C.id Y) = V.id (C.Hom X Y) := by
  unfold postComp
  rw [← V.comp_assoc, C.id_comp, (V.leftUnitor (C.Hom X Y)).hom_inv]

private theorem preComp_id {V : SymMonCat.{u}} (C : VCat V) (X Y : C.Obj) :
    @preComp V C X X Y (C.id X) = V.id (C.Hom X Y) := by
  unfold preComp
  rw [← V.comp_assoc, C.comp_id, (V.rightUnitor (C.Hom X Y)).hom_inv]

private theorem postComp_comp {V : SymMonCat.{u}} (C : VCat V) (W : C.Obj) {X Y Z : C.Obj}
    (g : V.Hom V.unitObj (C.Hom Y Z)) (f : V.Hom V.unitObj (C.Hom X Y)) :
    V.comp (@postComp V C W Y Z g) (@postComp V C W X Y f) = @postComp V C W X Z (uComp C g f) := by
  unfold postComp uComp postComp
  rw [V.comp_assoc (C.comp W Y Z), V.comp_assoc (V.tensorMap g (V.id (C.Hom W Y)))]
  rw [leftUnitor_inv_nat V (V.comp (C.comp W X Y) (V.comp (V.tensorMap f (V.id (C.Hom W X))) (V.leftUnitor (C.Hom W X)).inv))]
  rw [← V.comp_assoc (V.tensorMap g (V.id (C.Hom W Y))), ← V.tensor_comp, V.comp_id, V.id_comp]
  have hsplit : V.tensorMap g (V.comp (C.comp W X Y) (V.comp (V.tensorMap f (V.id (C.Hom W X))) (V.leftUnitor (C.Hom W X)).inv)) =
      V.comp (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y))
        (V.comp (V.tensorMap g (V.tensorMap f (V.id (C.Hom W X))))
          (V.tensorMap (V.id V.unitObj) (V.leftUnitor (C.Hom W X)).inv)) := by
    rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id]
  rw [hsplit]
  rw [← V.comp_assoc (C.comp W Y Z), ← V.comp_assoc (C.comp W Y Z), ← C.comp_assoc W X Y Z]
  rw [V.comp_assoc (C.comp W X Z), V.comp_assoc (C.comp W X Z)]
  congr 1
  rw [V.comp_assoc (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X)))]
  rw [V.comp_assoc (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X)))]
  rw [← V.comp_assoc (V.assoc (C.Hom Y Z) (C.Hom X Y) (C.Hom W X)).inv]
  rw [assoc_inv_nat V g f (V.id (C.Hom W X))]
  have htri : V.comp (V.assoc V.unitObj V.unitObj (C.Hom W X)).inv
      (V.tensorMap (V.id V.unitObj) (V.leftUnitor (C.Hom W X)).inv) =
      V.tensorMap (V.leftUnitor V.unitObj).inv (V.id (C.Hom W X)) := by
    apply iso_comp_cancel_left (V.assoc V.unitObj V.unitObj (C.Hom W X))
    rw [← V.comp_assoc, (V.assoc V.unitObj V.unitObj (C.Hom W X)).hom_inv, V.id_comp]
    have h := V.triangle V.unitObj (C.Hom W X)
    rw [← leftUnitor_unit_eq_rightUnitor_unit V] at h
    have h' : V.comp (V.tensorMap (V.id V.unitObj) (V.leftUnitor (C.Hom W X)).hom)
        (V.comp (V.assoc V.unitObj V.unitObj (C.Hom W X)).hom
          (V.tensorMap (V.leftUnitor V.unitObj).inv (V.id (C.Hom W X)))) =
        V.id (V.tensorObj V.unitObj (C.Hom W X)) := by
      rw [← V.comp_assoc, h, ← V.tensor_comp, (V.leftUnitor V.unitObj).hom_inv, V.id_comp, V.tensor_id]
    have h'' := congrArg (V.comp (V.tensorMap (V.id V.unitObj) (V.leftUnitor (C.Hom W X)).inv)) h'
    rw [← V.comp_assoc, ← V.tensor_comp, V.id_comp, (V.leftUnitor (C.Hom W X)).inv_hom, V.tensor_id, V.id_comp, V.comp_id] at h''
    exact h''.symm
  rw [V.comp_assoc (V.tensorMap (V.tensorMap g f) (V.id (C.Hom W X))), htri]
  rw [← V.tensor_comp, V.id_comp]
  rw [← V.comp_assoc (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X))), ← V.tensor_comp, V.id_comp]
  congr 1
  congr 1
  rw [V.comp_assoc (C.comp X Y Z), V.comp_assoc (V.tensorMap g (V.id (C.Hom X Y)))]
  rw [leftUnitor_inv_nat V f, ← V.comp_assoc (V.tensorMap g (V.id (C.Hom X Y))), ← V.tensor_comp, V.comp_id, V.id_comp]

private theorem uComp_eq_preComp {V : SymMonCat.{u}} (C : VCat V) {X Y Z : C.Obj}
    (g : V.Hom V.unitObj (C.Hom Y Z)) (f : V.Hom V.unitObj (C.Hom X Y)) :
    uComp C g f = V.comp (preComp C f) g := by
  unfold uComp postComp preComp
  have h1 : V.comp (V.comp (V.tensorMap g (V.id (C.Hom X Y))) (V.leftUnitor (C.Hom X Y)).inv) f =
      V.comp (V.tensorMap g f) (V.leftUnitor V.unitObj).inv := by
    rw [V.comp_assoc, leftUnitor_inv_nat V f, ← V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp]
  have h2 : V.comp (V.comp (V.tensorMap (V.id (C.Hom Y Z)) f) (V.rightUnitor (C.Hom Y Z)).inv) g =
      V.comp (V.tensorMap g f) (V.rightUnitor V.unitObj).inv := by
    rw [V.comp_assoc, rightUnitor_inv_nat V g, ← V.comp_assoc, ← V.tensor_comp, V.id_comp, V.comp_id]
  have hinv : (V.leftUnitor V.unitObj).inv = (V.rightUnitor V.unitObj).inv := by
    apply iso_comp_cancel_left (V.leftUnitor V.unitObj)
    rw [(V.leftUnitor V.unitObj).hom_inv, leftUnitor_unit_eq_rightUnitor_unit V, (V.rightUnitor V.unitObj).hom_inv]
  rw [V.comp_assoc (C.comp X Y Z), V.comp_assoc (C.comp X Y Z), h1, h2, hinv]

private theorem preComp_comp {V : SymMonCat.{u}} (C : VCat V) (Z : C.Obj) {W X Y : C.Obj}
    (g : V.Hom V.unitObj (C.Hom X Y)) (f : V.Hom V.unitObj (C.Hom W X)) :
    V.comp (@preComp V C W X Z f) (@preComp V C X Y Z g) = @preComp V C W Y Z (uComp C g f) := by
  rw [uComp_eq_preComp C g f]
  unfold preComp
  rw [V.comp_assoc (C.comp W X Z), V.comp_assoc (V.tensorMap (V.id (C.Hom X Z)) f)]
  rw [rightUnitor_inv_nat V (V.comp (C.comp X Y Z) (V.comp (V.tensorMap (V.id (C.Hom Y Z)) g) (V.rightUnitor (C.Hom Y Z)).inv))]
  rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom X Z)) f), ← V.tensor_comp, V.id_comp, V.comp_id]
  have hsplit : V.tensorMap (V.comp (C.comp X Y Z) (V.comp (V.tensorMap (V.id (C.Hom Y Z)) g) (V.rightUnitor (C.Hom Y Z)).inv)) f =
      V.comp (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X)))
        (V.comp (V.tensorMap (V.tensorMap (V.id (C.Hom Y Z)) g) f)
          (V.tensorMap (V.rightUnitor (C.Hom Y Z)).inv (V.id V.unitObj))) := by
    rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id]
  rw [hsplit]
  have h1 : V.comp (C.comp W X Z) (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X))) =
      V.comp (V.comp (C.comp W Y Z) (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y)))
        (V.assoc (C.Hom Y Z) (C.Hom X Y) (C.Hom W X)).hom := by
    rw [← C.comp_assoc W X Y Z, V.comp_assoc, V.comp_assoc, (V.assoc (C.Hom Y Z) (C.Hom X Y) (C.Hom W X)).inv_hom, V.comp_id]
  rw [← V.comp_assoc (C.comp W X Z), ← V.comp_assoc (C.comp W X Z), h1]
  rw [V.comp_assoc (C.comp W Y Z), V.comp_assoc (C.comp W Y Z), V.comp_assoc (C.comp W Y Z)]
  congr 1
  rw [V.comp_assoc (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y))]
  rw [V.comp_assoc (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y))]
  rw [← V.comp_assoc (V.assoc (C.Hom Y Z) (C.Hom X Y) (C.Hom W X)).hom]
  rw [V.assoc_nat (V.id (C.Hom Y Z)) g f]
  have hcoh : V.comp (V.assoc (C.Hom Y Z) V.unitObj V.unitObj).hom
      (V.tensorMap (V.rightUnitor (C.Hom Y Z)).inv (V.id V.unitObj)) =
      V.tensorMap (V.id (C.Hom Y Z)) (V.rightUnitor V.unitObj).inv := by
    have hrt := rightUnitor_tensor V (C.Hom Y Z) V.unitObj
    have h2 : V.comp (V.tensorMap (V.id (C.Hom Y Z)) (V.rightUnitor V.unitObj).hom)
        (V.comp (V.assoc (C.Hom Y Z) V.unitObj V.unitObj).hom
          (V.tensorMap (V.rightUnitor (C.Hom Y Z)).inv (V.id V.unitObj))) =
        V.id (V.tensorObj (C.Hom Y Z) V.unitObj) := by
      rw [← V.comp_assoc, hrt]
      have hrn := V.rightUnitor_nat (V.rightUnitor (C.Hom Y Z)).inv
      have hrn2 : V.comp (V.rightUnitor (V.tensorObj (C.Hom Y Z) V.unitObj)).hom
          (V.tensorMap (V.rightUnitor (C.Hom Y Z)).inv (V.id V.unitObj)) =
          V.comp (V.rightUnitor (C.Hom Y Z)).inv (V.rightUnitor (C.Hom Y Z)).hom := by
        exact hrn
      rw [hrn2, (V.rightUnitor (C.Hom Y Z)).inv_hom]
    have h3 := congrArg (V.comp (V.tensorMap (V.id (C.Hom Y Z)) (V.rightUnitor V.unitObj).inv)) h2
    rw [← V.comp_assoc, ← V.tensor_comp, V.id_comp, (V.rightUnitor V.unitObj).inv_hom, V.tensor_id, V.id_comp, V.comp_id] at h3
    exact h3
  rw [V.comp_assoc (V.tensorMap (V.id (C.Hom Y Z)) (V.tensorMap g f)), hcoh]
  rw [← V.tensor_comp, V.id_comp]
  rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y)), ← V.tensor_comp, V.id_comp]
  congr 1
  congr 1
  rw [V.comp_assoc (C.comp W X Y), V.comp_assoc (V.tensorMap (V.id (C.Hom X Y)) f)]
  rw [rightUnitor_inv_nat V g, ← V.comp_assoc (V.tensorMap (V.id (C.Hom X Y)) f), ← V.tensor_comp, V.id_comp, V.comp_id]

private theorem postComp_preComp {V : SymMonCat.{u}} (C : VCat V) {W X Y Z : C.Obj}
    (g : V.Hom V.unitObj (C.Hom Y Z)) (f : V.Hom V.unitObj (C.Hom W X)) :
    V.comp (@postComp V C W Y Z g) (@preComp V C W X Y f) =
    V.comp (@preComp V C W X Z f) (@postComp V C X Y Z g) := by
  unfold postComp preComp
  rw [V.comp_assoc (C.comp W Y Z), V.comp_assoc (V.tensorMap g (V.id (C.Hom W Y)))]
  rw [leftUnitor_inv_nat V (V.comp (C.comp W X Y) (V.comp (V.tensorMap (V.id (C.Hom X Y)) f) (V.rightUnitor (C.Hom X Y)).inv))]
  rw [← V.comp_assoc (V.tensorMap g (V.id (C.Hom W Y))), ← V.tensor_comp, V.comp_id, V.id_comp]
  have hsplitL : V.tensorMap g (V.comp (C.comp W X Y) (V.comp (V.tensorMap (V.id (C.Hom X Y)) f) (V.rightUnitor (C.Hom X Y)).inv)) =
      V.comp (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y))
        (V.comp (V.tensorMap g (V.tensorMap (V.id (C.Hom X Y)) f))
          (V.tensorMap (V.id V.unitObj) (V.rightUnitor (C.Hom X Y)).inv)) := by
    rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id]
  rw [hsplitL, ← V.comp_assoc (C.comp W Y Z), ← V.comp_assoc (C.comp W Y Z), ← C.comp_assoc W X Y Z]
  have hRfull : V.comp (V.comp (C.comp W X Z) (V.comp (V.tensorMap (V.id (C.Hom X Z)) f) (V.rightUnitor (C.Hom X Z)).inv))
      (V.comp (C.comp X Y Z) (V.comp (V.tensorMap g (V.id (C.Hom X Y))) (V.leftUnitor (C.Hom X Y)).inv)) =
      V.comp (C.comp W X Z)
        (V.comp (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X)))
          (V.comp (V.tensorMap (V.tensorMap g (V.id (C.Hom X Y))) f)
            (V.comp (V.tensorMap (V.leftUnitor (C.Hom X Y)).inv (V.id V.unitObj)) (V.rightUnitor (C.Hom X Y)).inv))) := by
    rw [V.comp_assoc (C.comp W X Z), V.comp_assoc (V.tensorMap (V.id (C.Hom X Z)) f)]
    rw [rightUnitor_inv_nat V (V.comp (C.comp X Y Z) (V.comp (V.tensorMap g (V.id (C.Hom X Y))) (V.leftUnitor (C.Hom X Y)).inv))]
    rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom X Z)) f), ← V.tensor_comp, V.id_comp, V.comp_id]
    have hsplitR : V.tensorMap (V.comp (C.comp X Y Z) (V.comp (V.tensorMap g (V.id (C.Hom X Y))) (V.leftUnitor (C.Hom X Y)).inv)) f =
        V.comp (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X)))
          (V.comp (V.tensorMap (V.tensorMap g (V.id (C.Hom X Y))) f)
            (V.tensorMap (V.leftUnitor (C.Hom X Y)).inv (V.id V.unitObj))) := by
      rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id]
    rw [hsplitR, V.comp_assoc, V.comp_assoc]
  rw [hRfull, V.comp_assoc (C.comp W X Z), V.comp_assoc (C.comp W X Z)]
  congr 1
  rw [V.comp_assoc (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X)))]
  rw [V.comp_assoc (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X)))]
  congr 1
  rw [← V.comp_assoc (V.assoc (C.Hom Y Z) (C.Hom X Y) (C.Hom W X)).inv]
  rw [assoc_inv_nat V g (V.id (C.Hom X Y)) f]
  rw [V.comp_assoc, V.comp_assoc]
  congr 1
  apply iso_comp_cancel_left (V.assoc V.unitObj (C.Hom X Y) V.unitObj)
  rw [← V.comp_assoc, (V.assoc V.unitObj (C.Hom X Y) V.unitObj).hom_inv, V.id_comp]
  have h1 : V.comp (V.leftUnitor (C.Hom X Y)).hom
      (V.comp (V.tensorMap (V.id V.unitObj) (V.rightUnitor (C.Hom X Y)).hom)
        (V.comp (V.assoc V.unitObj (C.Hom X Y) V.unitObj).hom
          (V.comp (V.tensorMap (V.leftUnitor (C.Hom X Y)).inv (V.id V.unitObj)) (V.rightUnitor (C.Hom X Y)).inv))) =
      V.id (C.Hom X Y) := by
    rw [← V.comp_assoc (V.tensorMap (V.id V.unitObj) (V.rightUnitor (C.Hom X Y)).hom), rightUnitor_tensor V V.unitObj (C.Hom X Y)]
    rw [← V.comp_assoc (V.rightUnitor (V.tensorObj V.unitObj (C.Hom X Y))).hom]
    rw [V.rightUnitor_nat (V.leftUnitor (C.Hom X Y)).inv]
    rw [V.comp_assoc (V.leftUnitor (C.Hom X Y)).inv, (V.rightUnitor (C.Hom X Y)).hom_inv, V.comp_id]
    exact (V.leftUnitor (C.Hom X Y)).hom_inv
  have h2 := congrArg (fun k => V.comp (V.tensorMap (V.id V.unitObj) (V.rightUnitor (C.Hom X Y)).inv) (V.comp (V.leftUnitor (C.Hom X Y)).inv k)) h1
  rw [V.comp_id] at h2
  rw [← V.comp_assoc (V.leftUnitor (C.Hom X Y)).inv, (V.leftUnitor (C.Hom X Y)).inv_hom, V.id_comp] at h2
  rw [← V.comp_assoc (V.tensorMap (V.id V.unitObj) (V.rightUnitor (C.Hom X Y)).inv), ← V.tensor_comp, V.id_comp,
    (V.rightUnitor (C.Hom X Y)).inv_hom, V.tensor_id, V.id_comp] at h2
  exact h2.symm

private theorem postComp_comp_C {V : SymMonCat.{u}} (C : VCat V) {X Y Z W : C.Obj}
    (g : V.Hom V.unitObj (C.Hom Z W)) :
    V.comp (@postComp V C X Z W g) (C.comp X Y Z) =
    V.comp (C.comp X Y W) (V.tensorMap (@postComp V C Y Z W g) (V.id (C.Hom X Y))) := by
  unfold postComp
  rw [V.comp_assoc (C.comp X Z W), V.comp_assoc (V.tensorMap g (V.id (C.Hom X Z)))]
  rw [leftUnitor_inv_nat V (C.comp X Y Z)]
  rw [← V.comp_assoc (V.tensorMap g (V.id (C.Hom X Z))), ← V.tensor_comp, V.comp_id, V.id_comp]
  have hsp : V.tensorMap g (C.comp X Y Z) = V.comp (V.tensorMap (V.id (C.Hom Z W)) (C.comp X Y Z)) (V.tensorMap g (V.id (V.tensorObj (C.Hom Y Z) (C.Hom X Y)))) := by
    rw [← V.tensor_comp, V.id_comp, V.comp_id]
  rw [hsp, ← V.comp_assoc (C.comp X Z W), ← V.comp_assoc (C.comp X Z W), ← C.comp_assoc X Y Z W]
  rw [V.comp_assoc (C.comp X Y W), V.comp_assoc (C.comp X Y W)]
  congr 1
  rw [V.comp_assoc (V.tensorMap (C.comp Y Z W) (V.id (C.Hom X Y))), V.comp_assoc (V.tensorMap (C.comp Y Z W) (V.id (C.Hom X Y)))]
  rw [← V.tensor_id (C.Hom Y Z) (C.Hom X Y), assoc_inv_nat V g (V.id (C.Hom Y Z)) (V.id (C.Hom X Y))]
  rw [V.comp_assoc (V.tensorMap (V.tensorMap g (V.id (C.Hom Y Z))) (V.id (C.Hom X Y))), leftUnitor_tensor_inv V (C.Hom Y Z) (C.Hom X Y)]
  rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.id_comp]

private theorem preComp_comp_C {V : SymMonCat.{u}} (C : VCat V) {W X Y Z : C.Obj}
    (f : V.Hom V.unitObj (C.Hom W X)) :
    V.comp (@preComp V C W X Z f) (C.comp X Y Z) =
    V.comp (C.comp W Y Z) (V.tensorMap (V.id (C.Hom Y Z)) (@preComp V C W X Y f)) := by
  unfold preComp
  rw [V.comp_assoc (C.comp W X Z), V.comp_assoc (V.tensorMap (V.id (C.Hom X Z)) f)]
  rw [rightUnitor_inv_nat V (C.comp X Y Z)]
  rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom X Z)) f), ← V.tensor_comp, V.id_comp, V.comp_id]
  have hsp : V.tensorMap (C.comp X Y Z) f = V.comp (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X))) (V.tensorMap (V.id (V.tensorObj (C.Hom Y Z) (C.Hom X Y))) f) := by
    rw [← V.tensor_comp, V.comp_id, V.id_comp]
  rw [hsp]
  have h1 : V.comp (C.comp W X Z) (V.tensorMap (C.comp X Y Z) (V.id (C.Hom W X))) =
      V.comp (V.comp (C.comp W Y Z) (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y)))
        (V.assoc (C.Hom Y Z) (C.Hom X Y) (C.Hom W X)).hom := by
    rw [← C.comp_assoc W X Y Z, V.comp_assoc, V.comp_assoc, (V.assoc (C.Hom Y Z) (C.Hom X Y) (C.Hom W X)).inv_hom, V.comp_id]
  rw [← V.comp_assoc (C.comp W X Z), ← V.comp_assoc (C.comp W X Z), h1]
  rw [V.comp_assoc (C.comp W Y Z), V.comp_assoc (C.comp W Y Z), V.comp_assoc (C.comp W Y Z)]
  congr 1
  rw [V.comp_assoc (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y)), V.comp_assoc (V.tensorMap (V.id (C.Hom Y Z)) (C.comp W X Y))]
  rw [← V.tensor_id (C.Hom Y Z) (C.Hom X Y), V.assoc_nat (V.id (C.Hom Y Z)) (V.id (C.Hom X Y)) f]
  have hrt_inv : V.comp (V.assoc (C.Hom Y Z) (C.Hom X Y) V.unitObj).hom
      (V.rightUnitor (V.tensorObj (C.Hom Y Z) (C.Hom X Y))).inv =
      V.tensorMap (V.id (C.Hom Y Z)) (V.rightUnitor (C.Hom X Y)).inv := by
    have h2 : V.comp (V.tensorMap (V.id (C.Hom Y Z)) (V.rightUnitor (C.Hom X Y)).hom)
        (V.comp (V.assoc (C.Hom Y Z) (C.Hom X Y) V.unitObj).hom
          (V.rightUnitor (V.tensorObj (C.Hom Y Z) (C.Hom X Y))).inv) =
        V.id (V.tensorObj (C.Hom Y Z) (C.Hom X Y)) := by
      rw [← V.comp_assoc, rightUnitor_tensor V (C.Hom Y Z) (C.Hom X Y),
        (V.rightUnitor (V.tensorObj (C.Hom Y Z) (C.Hom X Y))).hom_inv]
    have h3 := congrArg (V.comp (V.tensorMap (V.id (C.Hom Y Z)) (V.rightUnitor (C.Hom X Y)).inv)) h2
    rw [← V.comp_assoc, ← V.tensor_comp, V.id_comp, (V.rightUnitor (C.Hom X Y)).inv_hom, V.tensor_id, V.id_comp, V.comp_id] at h3
    exact h3
  rw [V.comp_assoc (V.tensorMap (V.id (C.Hom Y Z)) (V.tensorMap (V.id (C.Hom X Y)) f)), hrt_inv]
  rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.id_comp]

private theorem uComp_id_left {V : SymMonCat.{u}} (C : VCat V) {X Y : C.Obj}
    (f : V.Hom V.unitObj (C.Hom X Y)) : uComp C (C.id Y) f = f := by
  unfold uComp
  rw [postComp_id, V.id_comp]

private theorem uComp_id_right {V : SymMonCat.{u}} (C : VCat V) {X Y : C.Obj}
    (f : V.Hom V.unitObj (C.Hom X Y)) : uComp C f (C.id X) = f := by
  rw [uComp_eq_preComp, preComp_id, V.id_comp]

private theorem uComp_assoc {V : SymMonCat.{u}} (C : VCat V) {W X Y Z : C.Obj}
    (h : V.Hom V.unitObj (C.Hom Y Z)) (g : V.Hom V.unitObj (C.Hom X Y)) (f : V.Hom V.unitObj (C.Hom W X)) :
    uComp C (uComp C h g) f = uComp C h (uComp C g f) := by
  show V.comp (@postComp V C W X Z (uComp C h g)) f = V.comp (@postComp V C W Y Z h) (V.comp (@postComp V C W X Y g) f)
  rw [← postComp_comp, V.comp_assoc]

private theorem functor_postComp {V : SymMonCat.{u}} {C D : VCat V} (F : VFunctor C D) {X Y Z : C.Obj}
    (g : V.Hom V.unitObj (C.Hom Y Z)) :
    V.comp (F.map X Z) (@postComp V C X Y Z g) =
    V.comp (@postComp V D (F.obj X) (F.obj Y) (F.obj Z) (V.comp (F.map Y Z) g)) (F.map X Y) := by
  unfold postComp
  rw [← V.comp_assoc, F.map_comp]
  rw [V.comp_assoc (D.comp (F.obj X) (F.obj Y) (F.obj Z))]
  rw [← V.comp_assoc (V.tensorMap (F.map Y Z) (F.map X Y)), ← V.tensor_comp, V.comp_id]
  rw [V.comp_assoc (D.comp (F.obj X) (F.obj Y) (F.obj Z))]
  congr 1
  rw [V.comp_assoc (V.tensorMap (V.comp (F.map Y Z) g) (V.id (D.Hom (F.obj X) (F.obj Y))))]
  rw [leftUnitor_inv_nat V (F.map X Y)]
  rw [← V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp]

private theorem functor_preComp {V : SymMonCat.{u}} {C D : VCat V} (F : VFunctor C D) {X Y Z : C.Obj}
    (f : V.Hom V.unitObj (C.Hom X Y)) :
    V.comp (F.map X Z) (@preComp V C X Y Z f) =
    V.comp (@preComp V D (F.obj X) (F.obj Y) (F.obj Z) (V.comp (F.map X Y) f)) (F.map Y Z) := by
  unfold preComp
  rw [← V.comp_assoc, F.map_comp]
  rw [V.comp_assoc (D.comp (F.obj X) (F.obj Y) (F.obj Z))]
  rw [← V.comp_assoc (V.tensorMap (F.map Y Z) (F.map X Y)), ← V.tensor_comp, V.comp_id]
  rw [V.comp_assoc (D.comp (F.obj X) (F.obj Y) (F.obj Z))]
  congr 1
  rw [V.comp_assoc (V.tensorMap (V.id (D.Hom (F.obj Y) (F.obj Z))) (V.comp (F.map X Y) f))]
  rw [rightUnitor_inv_nat V (F.map Y Z)]
  rw [← V.comp_assoc, ← V.tensor_comp, V.id_comp, V.comp_id]

private theorem functor_uComp {V : SymMonCat.{u}} {C D : VCat V} (F : VFunctor C D) {X Y Z : C.Obj}
    (g : V.Hom V.unitObj (C.Hom Y Z)) (f : V.Hom V.unitObj (C.Hom X Y)) :
    V.comp (F.map X Z) (uComp C g f) = uComp D (V.comp (F.map Y Z) g) (V.comp (F.map X Y) f) := by
  unfold uComp
  rw [← V.comp_assoc, functor_postComp, V.comp_assoc]

/-!
## Section 2: Part (1) — Free-Forgetful Enriched Adjunction & Weighted Colimit Preservation
-/

private abbrev freeObj {V : SymMonCat.{u}} {C : VCat V} (M : VMonad C) (X : C.Obj) : VAlg M where
  carrier := M.T.obj X
  act := M.mu.app X
  act_unit := M.mu_eta_left X
  act_assoc := M.mu_assoc X

private def freeVFunctor {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M) :
    VFunctor C EM.toVCat where
  obj X := freeObj M X
  map X Y := (EM.eqData (freeObj M X) (freeObj M Y)).lift (M.T.map X Y) (by dsimp only [freeObj]; rw [V.comp_assoc]; exact M.mu.nat X Y)
  map_id X := by
    dsimp only [VEMCat.toVCat]
    let hEq := EM.eqData (freeObj M X) (freeObj M X)
    have h1 : V.comp (EM.incl (freeObj M X) (freeObj M X))
        (V.comp (hEq.lift (M.T.map X X) (by dsimp only [freeObj]; rw [V.comp_assoc]; exact M.mu.nat X X)) (C.id X)) =
        C.id (M.T.obj X) := by
      rw [← V.comp_assoc, hEq.lift_fac, M.T.map_id]
    have h2 : V.comp (EM.incl (freeObj M X) (freeObj M X)) (EM.id (freeObj M X)) = C.id (M.T.obj X) :=
      EM.incl_id (freeObj M X)
    have hu1 := hEq.lift_uniq (C.id (M.T.obj X)) (by
      rw [← h2, ← V.comp_assoc, hEq.fork, V.comp_assoc]) _ h1
    have hu2 := hEq.lift_uniq (C.id (M.T.obj X)) (by
      rw [← h2, ← V.comp_assoc, hEq.fork, V.comp_assoc]) _ h2
    exact hu1.trans hu2.symm
  map_comp X Y Z := by
    dsimp only [VEMCat.toVCat]
    let hEq := EM.eqData (freeObj M X) (freeObj M Z)
    have h1 : V.comp (EM.incl (freeObj M X) (freeObj M Z))
        (V.comp (hEq.lift (M.T.map X Z) (by dsimp only [freeObj]; rw [V.comp_assoc]; exact M.mu.nat X Z)) (C.comp X Y Z)) =
        V.comp (M.T.map X Z) (C.comp X Y Z) := by
      rw [← V.comp_assoc, hEq.lift_fac]
    have h2 : V.comp (EM.incl (freeObj M X) (freeObj M Z))
        (V.comp (EM.comp (freeObj M X) (freeObj M Y) (freeObj M Z))
          (V.tensorMap ((EM.eqData (freeObj M Y) (freeObj M Z)).lift (M.T.map Y Z) (by dsimp only [freeObj]; rw [V.comp_assoc]; exact M.mu.nat Y Z))
            ((EM.eqData (freeObj M X) (freeObj M Y)).lift (M.T.map X Y) (by dsimp only [freeObj]; rw [V.comp_assoc]; exact M.mu.nat X Y)))) =
        V.comp (M.T.map X Z) (C.comp X Y Z) := by
      rw [← V.comp_assoc, EM.incl_comp, V.comp_assoc, ← V.tensor_comp,
        (EM.eqData (freeObj M Y) (freeObj M Z)).lift_fac,
        (EM.eqData (freeObj M X) (freeObj M Y)).lift_fac,
        ← M.T.map_comp]
    have hfork : V.comp (V.comp (postComp C (freeObj M Z).act) (M.T.map (freeObj M X).carrier (freeObj M Z).carrier))
        (V.comp (M.T.map X Z) (C.comp X Y Z)) =
        V.comp (preComp C (freeObj M X).act) (V.comp (M.T.map X Z) (C.comp X Y Z)) := by
      dsimp only [freeObj] at h1 hEq ⊢
      rw [← h1, ← V.comp_assoc, hEq.fork, V.comp_assoc]
    have hu1 := hEq.lift_uniq _ hfork _ h1
    have hu2 := hEq.lift_uniq _ hfork _ h2
    exact hu1.trans hu2.symm

private theorem eqData_monic {V : SmallCat.{u}} {E X Y Z : V.Obj}
    {e : V.Hom E X} {f g : V.Hom X Y} (eqd : EqualizerData V e f g)
    {u v : V.Hom Z E} (h : V.comp e u = V.comp e v) : u = v := by
  have hfork : V.comp f (V.comp e u) = V.comp g (V.comp e u) := by
    rw [← V.comp_assoc, eqd.fork, V.comp_assoc]
  have hu := eqd.lift_uniq (V.comp e u) hfork u rfl
  have hv := eqd.lift_uniq (V.comp e u) hfork v h.symm
  exact hu.trans hv.symm

private def freeForgetHomIso {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    (X : C.Obj) (B : VAlg M) :
    CatIso V.toSmallCat (EM.Hom (freeObj M X) B) (C.Hom X B.carrier) :=
  let hfork :
      V.comp (V.comp (@postComp V C (M.T.obj (M.T.obj X)) (M.T.obj B.carrier) B.carrier B.act)
        (M.T.map (M.T.obj X) B.carrier))
        (V.comp (@postComp V C (M.T.obj X) (M.T.obj B.carrier) B.carrier B.act) (M.T.map X B.carrier)) =
      V.comp (@preComp V C (M.T.obj (M.T.obj X)) (M.T.obj X) B.carrier (M.mu.app X))
        (V.comp (@postComp V C (M.T.obj X) (M.T.obj B.carrier) B.carrier B.act) (M.T.map X B.carrier)) := by
    rw [V.comp_assoc (postComp C B.act), ← V.comp_assoc (M.T.map (M.T.obj X) B.carrier)]
    rw [functor_postComp M.T B.act]
    rw [← V.comp_assoc (postComp C B.act), ← V.comp_assoc (postComp C B.act), postComp_comp, ← B.act_assoc]
    let μB : V.Hom V.unitObj (C.Hom (M.T.obj (M.T.obj B.carrier)) (M.T.obj B.carrier)) := M.mu.app B.carrier
    let μX : V.Hom V.unitObj (C.Hom (M.T.obj (M.T.obj X)) (M.T.obj X)) := M.mu.app X
    change V.comp (V.comp (postComp C (uComp C B.act μB)) (M.T.map (M.T.obj X) (M.T.obj B.carrier))) (M.T.map X B.carrier) =
      V.comp (preComp C μX) (V.comp (postComp C B.act) (M.T.map X B.carrier))
    rw [← postComp_comp, V.comp_assoc (postComp C B.act), V.comp_assoc (postComp C B.act), V.comp_assoc (postComp C μB)]
    have hmunat : V.comp (postComp C μB) (V.comp (M.T.map (M.T.obj X) (M.T.obj B.carrier)) (M.T.map X B.carrier)) =
      V.comp (preComp C μX) (M.T.map X B.carrier) := M.mu.nat X B.carrier
    rw [hmunat, ← V.comp_assoc, postComp_preComp, V.comp_assoc]
  { hom := V.comp (@preComp V C X (M.T.obj X) B.carrier (M.eta.app X)) (EM.incl (freeObj M X) B)
    inv := (EM.eqData (freeObj M X) B).lift
      (V.comp (@postComp V C (M.T.obj X) (M.T.obj B.carrier) B.carrier B.act) (M.T.map X B.carrier)) hfork
    inv_hom := by
      apply eqData_monic (EM.eqData (freeObj M X) B)
      rw [← V.comp_assoc, (EM.eqData (freeObj M X) B).lift_fac, V.comp_id]
      let ηX : V.Hom V.unitObj (C.Hom X (M.T.obj X)) := M.eta.app X
      change V.comp (V.comp (postComp C B.act) (M.T.map X B.carrier)) (V.comp (preComp C ηX) (EM.incl (freeObj M X) B)) = _
      rw [V.comp_assoc (postComp C B.act), ← V.comp_assoc (M.T.map X B.carrier)]
      rw [functor_preComp M.T ηX]
      rw [← V.comp_assoc (postComp C B.act), ← V.comp_assoc (postComp C B.act), postComp_preComp]
      rw [V.comp_assoc (preComp C (V.comp (M.T.map X (M.T.obj X)) ηX))]
      rw [V.comp_assoc (preComp C (V.comp (M.T.map X (M.T.obj X)) ηX)), (EM.eqData (freeObj M X) B).fork]
      rw [← V.comp_assoc, preComp_comp]
      change V.comp (@preComp V C (M.T.obj X) (M.T.obj X) B.carrier (uComp C (M.mu.app X) (V.comp (M.T.map X (M.T.obj X)) (M.eta.app X))))
        (EM.incl (freeObj M X) B) = EM.incl (freeObj M X) B
      rw [M.mu_eta_right X, preComp_id, V.id_comp]
    hom_inv := by
      let ηX : V.Hom V.unitObj (C.Hom X (M.T.obj X)) := M.eta.app X
      let ηB : V.Hom V.unitObj (C.Hom B.carrier (M.T.obj B.carrier)) := M.eta.app B.carrier
      change V.comp (V.comp (preComp C ηX) (EM.incl (freeObj M X) B)) _ = _
      rw [V.comp_assoc, (EM.eqData (freeObj M X) B).lift_fac]
      rw [← V.comp_assoc, ← postComp_preComp, V.comp_assoc]
      have hetanat : V.comp (postComp C ηB) (V.id (C.Hom X B.carrier)) =
        V.comp (preComp C ηX) (M.T.map X B.carrier) := M.eta.nat X B.carrier
      rw [V.comp_id] at hetanat
      rw [← hetanat, postComp_comp]
      have hau : uComp C B.act ηB = C.id B.carrier := B.act_unit
      rw [hau, postComp_id] }

private theorem freeForget_nat_left {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {X X' : C.Obj} (B : VAlg M) :
    V.comp (C.comp X X' B.carrier) (V.tensorMap (freeForgetHomIso EM X' B).hom (V.id (C.Hom X X'))) =
    V.comp (freeForgetHomIso EM X B).hom
      (V.comp (EM.comp (freeObj M X) (freeObj M X') B)
        (V.tensorMap (V.id (EM.Hom (freeObj M X') B)) ((freeVFunctor EM).map X X'))) := by
  let ηX : V.Hom V.unitObj (C.Hom X (M.T.obj X)) := M.eta.app X
  let ηX' : V.Hom V.unitObj (C.Hom X' (M.T.obj X')) := M.eta.app X'
  change V.comp (C.comp X X' B.carrier) (V.tensorMap (V.comp (preComp C ηX') (EM.incl (freeObj M X') B)) (V.id (C.Hom X X'))) =
    V.comp (V.comp (preComp C ηX) (EM.incl (freeObj M X) B))
      (V.comp (EM.comp (freeObj M X) (freeObj M X') B)
        (V.tensorMap (V.id (EM.Hom (freeObj M X') B)) ((freeVFunctor EM).map X X')))
  rw [V.comp_assoc, ← V.comp_assoc (EM.incl (freeObj M X) B), EM.incl_comp]
  rw [V.comp_assoc (C.comp (M.T.obj X) (M.T.obj X') B.carrier)]
  dsimp only [freeVFunctor]
  rw [← V.tensor_comp, V.comp_id, (EM.eqData (freeObj M X) (freeObj M X')).lift_fac]
  rw [← V.comp_assoc (preComp C ηX), preComp_comp_C C ηX]
  rw [V.comp_assoc (C.comp X (M.T.obj X') B.carrier), ← V.tensor_comp, V.id_comp]
  have hetanat : V.comp (postComp C ηX') (V.id (C.Hom X X')) = V.comp (preComp C ηX) (M.T.map X X') := M.eta.nat X X'
  rw [V.comp_id] at hetanat
  rw [← hetanat]
  have hsp : V.tensorMap (EM.incl (freeObj M X') B) (postComp C ηX') =
      V.comp (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) (@postComp V C X X' (M.T.obj X') ηX'))
        (V.tensorMap (EM.incl (freeObj M X') B) (V.id (C.Hom X X'))) := by
    rw [← V.tensor_comp, V.id_comp, V.comp_id]
  rw [hsp, ← V.comp_assoc (C.comp X (M.T.obj X') B.carrier)]
  have hpc : V.comp (C.comp X (M.T.obj X') B.carrier) (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) (@postComp V C X X' (M.T.obj X') ηX')) =
      V.comp (C.comp X X' B.carrier) (V.tensorMap (@preComp V C X' (M.T.obj X') B.carrier ηX') (V.id (C.Hom X X'))) := by
    unfold postComp preComp
    have h1 : V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier))
        (V.comp (C.comp X X' (M.T.obj X')) (V.comp (V.tensorMap ηX' (V.id (C.Hom X X'))) (V.leftUnitor (C.Hom X X')).inv)) =
        V.comp (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) (C.comp X X' (M.T.obj X')))
          (V.comp (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) (V.tensorMap ηX' (V.id (C.Hom X X'))))
            (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) (V.leftUnitor (C.Hom X X')).inv)) := by
      rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.id_comp]
    have h2 : V.tensorMap (V.comp (C.comp X' (M.T.obj X') B.carrier)
        (V.comp (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) ηX') (V.rightUnitor (C.Hom (M.T.obj X') B.carrier)).inv))
        (V.id (C.Hom X X')) =
        V.comp (V.tensorMap (C.comp X' (M.T.obj X') B.carrier) (V.id (C.Hom X X')))
          (V.comp (V.tensorMap (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) ηX') (V.id (C.Hom X X')))
            (V.tensorMap (V.rightUnitor (C.Hom (M.T.obj X') B.carrier)).inv (V.id (C.Hom X X')))) := by
      rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.id_comp]
    rw [h1, h2, ← V.comp_assoc (C.comp X (M.T.obj X') B.carrier), ← C.comp_assoc X X' (M.T.obj X') B.carrier]
    rw [V.comp_assoc (C.comp X X' B.carrier)]
    congr 1
    rw [V.comp_assoc (V.tensorMap (C.comp X' (M.T.obj X') B.carrier) (V.id (C.Hom X X')))]
    congr 1
    rw [← V.comp_assoc (V.assoc (C.Hom (M.T.obj X') B.carrier) (C.Hom X' (M.T.obj X')) (C.Hom X X')).inv]
    rw [assoc_inv_nat V (V.id (C.Hom (M.T.obj X') B.carrier)) ηX' (V.id (C.Hom X X'))]
    rw [V.comp_assoc]
    congr 1
    apply iso_comp_cancel_left (V.assoc (C.Hom (M.T.obj X') B.carrier) V.unitObj (C.Hom X X'))
    rw [← V.comp_assoc, (V.assoc _ _ _).hom_inv, V.id_comp]
    have ht1 : V.comp (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) (V.leftUnitor (C.Hom X X')).hom)
        (V.comp (V.assoc (C.Hom (M.T.obj X') B.carrier) V.unitObj (C.Hom X X')).hom
          (V.tensorMap (V.rightUnitor (C.Hom (M.T.obj X') B.carrier)).inv (V.id (C.Hom X X')))) =
        V.id (V.tensorObj (C.Hom (M.T.obj X') B.carrier) (C.Hom X X')) := by
      rw [← V.comp_assoc, V.triangle, ← V.tensor_comp, (V.rightUnitor _).hom_inv, V.id_comp, V.tensor_id]
    have ht2 := congrArg (V.comp (V.tensorMap (V.id (C.Hom (M.T.obj X') B.carrier)) (V.leftUnitor (C.Hom X X')).inv)) ht1
    rw [← V.comp_assoc, ← V.tensor_comp, V.id_comp, (V.leftUnitor _).inv_hom, V.tensor_id, V.id_comp, V.comp_id] at ht2
    exact ht2.symm
  rw [hpc, V.comp_assoc, ← V.tensor_comp, V.id_comp]

private theorem freeForget_nat_right {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    (X : C.Obj) {B B' : VAlg M} :
    V.comp (C.comp X B.carrier B'.carrier) (V.tensorMap (EM.incl B B') (freeForgetHomIso EM X B).hom) =
    V.comp (freeForgetHomIso EM X B').hom (EM.comp (freeObj M X) B B') := by
  let ηX : V.Hom V.unitObj (C.Hom X (M.T.obj X)) := M.eta.app X
  change V.comp (C.comp X B.carrier B'.carrier) (V.tensorMap (EM.incl B B') (V.comp (preComp C ηX) (EM.incl (freeObj M X) B))) =
    V.comp (V.comp (preComp C ηX) (EM.incl (freeObj M X) B')) (EM.comp (freeObj M X) B B')
  rw [V.comp_assoc, EM.incl_comp, ← V.comp_assoc (preComp C ηX), preComp_comp_C C ηX]
  rw [V.comp_assoc, ← V.tensor_comp, V.id_comp]

private def freeForgetAdj {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M) :
    VAdjunction (freeVFunctor EM) EM.forget where
  homIso X B := freeForgetHomIso EM X B
  nat_left B := freeForget_nat_left EM B
  nat_right X := freeForget_nat_right EM X

private theorem VWeightedFamily.ext {V : SymMonCat.{u}} {J C : VCat V}
    {W : VWeight V J} {D : VFunctor J C} {X : V.Obj} {B : C.Obj}
    {f g : VWeightedFamily W D X B} (h : ∀ j, f.app j = g.app j) : f = g := by
  cases f; cases g; congr 1; funext j; exact h j

private def leftAdjoint_toFam {V : SymMonCat.{u}} {C D J : VCat V}
    {F : VFunctor C D} {U : VFunctor D C} (adj : VAdjunction F U)
    {W : VWeight V J} {G : VFunctor J C} (colim : VWeightedColimit W G)
    (X : V.Obj) (B : D.Obj) (h : V.Hom X (D.Hom (F.obj colim.colimObj) B)) :
    VWeightedFamily W (compVFunctor F G) X B where
  app j := V.comp (adj.homIso (G.obj j) B).inv ((colim.equiv X (U.obj B) (V.comp (adj.homIso colim.colimObj B).hom h)).app j)
  nat j k := by
    let fam := colim.equiv X (U.obj B) (V.comp (adj.homIso colim.colimObj B).hom h)
    dsimp only [compVFunctor] at *
    apply iso_comp_cancel_left (adj.homIso (G.obj j) B)
    rw [← V.comp_assoc, ← V.comp_assoc, (adj.homIso (G.obj j) B).hom_inv, V.id_comp]
    rw [fam.nat j k]
    have h1 : V.comp (adj.homIso (G.obj j) B).hom
        (V.comp (D.comp (F.obj (G.obj j)) (F.obj (G.obj k)) B)
          (V.tensorMap (V.id (D.Hom (F.obj (G.obj k)) B)) (F.map (G.obj j) (G.obj k)))) =
        V.comp (C.comp (G.obj j) (G.obj k) (U.obj B))
          (V.tensorMap (adj.homIso (G.obj k) B).hom (V.id (C.Hom (G.obj j) (G.obj k)))) :=
      (adj.nat_left (X := G.obj j) (X' := G.obj k) B).symm
    have h2 : V.comp (V.braiding (D.Hom (F.obj (G.obj j)) (F.obj (G.obj k))) (D.Hom (F.obj (G.obj k)) B)).hom
        (V.tensorMap (V.comp (F.map (G.obj j) (G.obj k)) (G.map j k))
          (V.comp (adj.homIso (G.obj k) B).inv (fam.app k))) =
        V.comp (V.tensorMap (V.id (D.Hom (F.obj (G.obj k)) B)) (F.map (G.obj j) (G.obj k)))
          (V.comp (V.tensorMap (adj.homIso (G.obj k) B).inv (V.id (C.Hom (G.obj j) (G.obj k))))
            (V.comp (V.braiding (C.Hom (G.obj j) (G.obj k)) (C.Hom (G.obj k) (U.obj B))).hom
              (V.tensorMap (G.map j k) (fam.app k)))) := by
      rw [V.braiding_nat (V.comp (F.map (G.obj j) (G.obj k)) (G.map j k)) (V.comp (adj.homIso (G.obj k) B).inv (fam.app k))]
      rw [V.braiding_nat (G.map j k) (fam.app k)]
      rw [← V.comp_assoc, ← V.comp_assoc, ← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id]
    rw [← V.comp_assoc (V.braiding (D.Hom (F.obj (G.obj j)) (F.obj (G.obj k))) (D.Hom (F.obj (G.obj k)) B)).hom, h2]
    rw [← V.comp_assoc (D.comp _ _ _), ← V.comp_assoc (D.comp _ _ _)]
    rw [← V.comp_assoc (adj.homIso (G.obj j) B).hom, ← V.comp_assoc (adj.homIso (G.obj j) B).hom]
    rw [h1]
    rw [V.comp_assoc (C.comp _ _ _), V.comp_assoc (C.comp _ _ _)]
    rw [← V.comp_assoc (V.tensorMap (adj.homIso (G.obj k) B).hom _), ← V.tensor_comp,
      (adj.homIso (G.obj k) B).hom_inv, V.id_comp, V.tensor_id, V.id_comp, V.comp_assoc]

private def leftAdjoint_fromFam {V : SymMonCat.{u}} {C D J : VCat V}
    {F : VFunctor C D} {U : VFunctor D C} (adj : VAdjunction F U)
    {W : VWeight V J} {G : VFunctor J C} (_colim : VWeightedColimit W G)
    (X : V.Obj) (B : D.Obj) (fam : VWeightedFamily W (compVFunctor F G) X B) :
    VWeightedFamily W G X (U.obj B) where
  app j := V.comp (adj.homIso (G.obj j) B).hom (fam.app j)
  nat j k := by
    let fj : V.Hom (V.tensorObj X (W.obj j)) (D.Hom (F.obj (G.obj j)) B) := fam.app j
    let fk : V.Hom (V.tensorObj X (W.obj k)) (D.Hom (F.obj (G.obj k)) B) := fam.app k
    have hfn : V.comp fj (V.tensorMap (V.id X) (W.act j k)) =
        V.comp (D.comp (F.obj (G.obj j)) (F.obj (G.obj k)) B)
          (V.comp (V.braiding (D.Hom (F.obj (G.obj j)) (F.obj (G.obj k))) (D.Hom (F.obj (G.obj k)) B)).hom
            (V.comp (V.tensorMap (V.comp (F.map (G.obj j) (G.obj k)) (G.map j k)) fk)
              (V.comp (V.assoc (J.Hom j k) X (W.obj k)).hom
                (V.comp (V.tensorMap (V.braiding X (J.Hom j k)).hom (V.id (W.obj k)))
                  (V.assoc X (J.Hom j k) (W.obj k)).inv)))) := fam.nat j k
    change V.comp (V.comp (adj.homIso (G.obj j) B).hom fj) (V.tensorMap (V.id X) (W.act j k)) = _
    rw [V.comp_assoc, hfn]
    have hnl := adj.nat_left (X := G.obj j) (X' := G.obj k) B
    have h2 : V.comp (V.braiding (D.Hom (F.obj (G.obj j)) (F.obj (G.obj k))) (D.Hom (F.obj (G.obj k)) B)).hom
        (V.tensorMap (V.comp (F.map (G.obj j) (G.obj k)) (G.map j k)) fk) =
        V.comp (V.tensorMap (V.id (D.Hom (F.obj (G.obj k)) B)) (F.map (G.obj j) (G.obj k)))
          (V.comp (V.braiding (C.Hom (G.obj j) (G.obj k)) (D.Hom (F.obj (G.obj k)) B)).hom
            (V.tensorMap (G.map j k) fk)) := by
      rw [V.braiding_nat, V.braiding_nat, ← V.comp_assoc, ← V.tensor_comp, V.id_comp]
    rw [← V.comp_assoc (V.braiding (D.Hom (F.obj (G.obj j)) (F.obj (G.obj k))) (D.Hom (F.obj (G.obj k)) B)).hom, h2]
    rw [← V.comp_assoc (D.comp _ _ _), ← V.comp_assoc (D.comp _ _ _)]
    rw [← V.comp_assoc (adj.homIso (G.obj j) B).hom, ← V.comp_assoc (adj.homIso (G.obj j) B).hom]
    rw [← hnl]
    rw [V.comp_assoc (C.comp _ _ _), V.comp_assoc (C.comp _ _ _)]
    rw [← V.comp_assoc (V.tensorMap (adj.homIso (G.obj k) B).hom _), ← V.braiding_nat (V.id (C.Hom (G.obj j) (G.obj k))) (adj.homIso (G.obj k) B).hom]
    rw [V.comp_assoc (V.braiding _ _).hom, V.comp_assoc (V.braiding _ _).hom]
    rw [← V.tensor_comp, V.id_comp]

private def leftAdjoint_equiv {V : SymMonCat.{u}} {C D J : VCat V}
    {F : VFunctor C D} {U : VFunctor D C} (adj : VAdjunction F U)
    {W : VWeight V J} {G : VFunctor J C} (colim : VWeightedColimit W G)
    (X : V.Obj) (B : D.Obj) :
    V.Hom X (D.Hom (F.obj colim.colimObj) B) ≃ VWeightedFamily W (compVFunctor F G) X B where
  toFun := leftAdjoint_toFam adj colim X B
  invFun := fun fam => V.comp (adj.homIso colim.colimObj B).inv ((colim.equiv X (U.obj B)).symm (leftAdjoint_fromFam adj colim X B fam))
  left_inv := fun h => by
    have hfam : leftAdjoint_fromFam adj colim X B (leftAdjoint_toFam adj colim X B h) =
        colim.equiv X (U.obj B) (V.comp (adj.homIso colim.colimObj B).hom h) := by
      apply VWeightedFamily.ext
      intro j
      dsimp only [leftAdjoint_fromFam, leftAdjoint_toFam, compVFunctor]
      rw [← V.comp_assoc, (adj.homIso (G.obj j) B).hom_inv, V.id_comp]
    dsimp only
    rw [hfam, (colim.equiv X (U.obj B)).symm_apply_apply, ← V.comp_assoc,
      (adj.homIso colim.colimObj B).inv_hom, V.id_comp]
  right_inv := fun fam => by
    apply VWeightedFamily.ext
    intro j
    dsimp only [leftAdjoint_toFam, leftAdjoint_fromFam]
    rw [← V.comp_assoc, (adj.homIso colim.colimObj B).hom_inv, V.id_comp,
      (colim.equiv X (U.obj B)).apply_symm_apply]
    dsimp only [leftAdjoint_fromFam]
    let fj : V.Hom (V.tensorObj X (W.obj j)) (D.Hom (F.obj (G.obj j)) B) := fam.app j
    change V.comp (adj.homIso (G.obj j) B).inv (V.comp (adj.homIso (G.obj j) B).hom fj) = fj
    rw [← V.comp_assoc, (adj.homIso (G.obj j) B).inv_hom, V.id_comp]

private def leftAdjoint_preserves_colimit {V : SymMonCat.{u}} {C D J : VCat V}
    {F : VFunctor C D} {U : VFunctor D C} (adj : VAdjunction F U)
    {W : VWeight V J} {G : VFunctor J C} (colim : VWeightedColimit W G) :
    VWeightedColimit W (compVFunctor F G) where
  colimObj := F.obj colim.colimObj
  equiv := leftAdjoint_equiv adj colim
  nat_X {X' X} B u h j := by
    dsimp only [leftAdjoint_equiv, Equiv.coe_fn_mk, leftAdjoint_toFam]
    rw [← V.comp_assoc (adj.homIso colim.colimObj B).hom, colim.nat_X (U.obj B) u _ j]
    exact (V.comp_assoc (adj.homIso (G.obj j) B).inv _ _).symm
  nat_B X {B B'} h j := by
    dsimp only [leftAdjoint_equiv, Equiv.coe_fn_mk, leftAdjoint_toFam]
    have hnat : V.comp (adj.homIso colim.colimObj B').hom
        (V.comp (D.comp (F.obj colim.colimObj) B B') (V.tensorMap (V.id (D.Hom B B')) h)) =
        V.comp (V.comp (C.comp colim.colimObj (U.obj B) (U.obj B'))
          (V.tensorMap (V.id (C.Hom (U.obj B) (U.obj B'))) (V.comp (adj.homIso colim.colimObj B).hom h)))
          (V.tensorMap (U.map B B') (V.id X)) := by
      rw [← V.comp_assoc, ← adj.nat_right colim.colimObj]
      rw [V.comp_assoc, V.comp_assoc, ← V.tensor_comp, ← V.tensor_comp, V.comp_id, V.id_comp, V.comp_id]
    rw [hnat, colim.nat_X (U.obj B') (V.tensorMap (U.map B B') (V.id X)) _ j]
    rw [colim.nat_B X (V.comp (adj.homIso colim.colimObj B).hom h) j]
    dsimp only [compVFunctor]
    apply iso_comp_cancel_left (adj.homIso (G.obj j) B')
    rw [← V.comp_assoc, (adj.homIso (G.obj j) B').hom_inv, V.id_comp]
    rw [← V.comp_assoc (adj.homIso (G.obj j) B').hom, ← adj.nat_right (G.obj j)]
    rw [V.comp_assoc (C.comp _ _ _), V.comp_assoc (C.comp _ _ _)]
    congr 1
    rw [← V.comp_assoc (V.tensorMap (U.map B B') _), ← V.tensor_comp, V.comp_id]
    rw [← V.comp_assoc (adj.homIso (G.obj j) B).hom, (adj.homIso (G.obj j) B).hom_inv, V.id_comp]
    rw [V.comp_assoc (V.tensorMap (V.id (C.Hom (U.obj B) (U.obj B'))) _)]
    rw [V.assoc_nat (U.map B B') (V.id X) (V.id (W.obj j))]
    rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom (U.obj B) (U.obj B'))) _), ← V.tensor_comp, V.id_comp]
    rw [V.tensor_id, V.comp_id]

/-!
## Section 3: Part (2a) — Enriched Linton Theorem (Pointwise Sufficiency)
-/

private theorem colim_unit_formula {V : SymMonCat.{u}} {J C : VCat V}
    {W : VWeight V J} {D : VFunctor J C} (colim : VWeightedColimit W D)
    (X : V.Obj) (B : C.Obj) (h : V.Hom X (C.Hom colim.colimObj B)) (j : J.Obj) :
    (colim.equiv X B h).app j =
    V.comp (C.comp (D.obj j) colim.colimObj B)
      (V.comp (V.tensorMap h ((colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)).app j))
        (V.comp (V.assoc X V.unitObj (W.obj j)).hom (V.tensorMap (V.rightUnitor X).inv (V.id (W.obj j))))) := by
  let u : V.Hom X (V.tensorObj (C.Hom colim.colimObj B) V.unitObj) :=
    V.comp (V.tensorMap h (V.id V.unitObj)) (V.rightUnitor X).inv
  have hu : V.comp (V.comp (C.comp colim.colimObj colim.colimObj B)
      (V.tensorMap (V.id (C.Hom colim.colimObj B)) (C.id colim.colimObj))) u = h := by
    rw [C.comp_id]
    dsimp only [u]
    rw [← V.comp_assoc, V.rightUnitor_nat h, V.comp_assoc, (V.rightUnitor X).hom_inv, V.comp_id]
  have h1 := colim.nat_X B u (V.comp (C.comp colim.colimObj colim.colimObj B)
    (V.tensorMap (V.id (C.Hom colim.colimObj B)) (C.id colim.colimObj))) j
  rw [hu, colim.nat_B V.unitObj (C.id colim.colimObj) j] at h1
  rw [h1]
  rw [V.comp_assoc (C.comp (D.obj j) colim.colimObj B)]
  congr 1
  dsimp only [u]
  rw [← V.id_comp (V.id (W.obj j)), V.tensor_comp]
  rw [V.comp_assoc (V.tensorMap (V.id (C.Hom colim.colimObj B)) _)]
  rw [← V.comp_assoc (V.assoc (C.Hom colim.colimObj B) V.unitObj (W.obj j)).hom]
  rw [V.assoc_nat h (V.id V.unitObj) (V.id (W.obj j))]
  rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom colim.colimObj B)) _)]
  rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom colim.colimObj B)) _), ← V.tensor_comp, V.id_comp]
  rw [V.tensor_id, V.comp_id, V.comp_assoc, V.id_comp]

private def preCompFamily {V : SymMonCat.{u}} {J E : VCat V} {W : VWeight V J}
    {A B : VFunctor J E} (τ : VNatTrans A B) (X : V.Obj) (Y : E.Obj)
    (fam : VWeightedFamily W B X Y) : VWeightedFamily W A X Y where
  app j := V.comp (@preComp V E (A.obj j) (B.obj j) Y (τ.app j)) (fam.app j)
  nat j k := by
    rw [V.comp_assoc, fam.nat j k]
    rw [← V.comp_assoc (preComp E (τ.app j)), preComp_comp_C E (τ.app j)]
    rw [V.comp_assoc (E.comp (A.obj j) (B.obj k) Y), ← V.comp_assoc (V.tensorMap (V.id (E.Hom (B.obj k) Y)) _)]
    rw [← V.braiding_nat (preComp E (τ.app j)) (V.id (E.Hom (B.obj k) Y))]
    rw [V.comp_assoc (V.braiding (E.Hom (A.obj j) (B.obj k)) (E.Hom (B.obj k) Y)).hom]
    rw [← V.comp_assoc (V.tensorMap (preComp E (τ.app j)) _), ← V.tensor_comp, V.id_comp]
    rw [← τ.nat j k]
    have hsp : V.tensorMap (V.comp (@postComp V E (A.obj j) (A.obj k) (B.obj k) (τ.app k)) (A.map j k)) (fam.app k) =
        V.comp (V.tensorMap (@postComp V E (A.obj j) (A.obj k) (B.obj k) (τ.app k)) (V.id (E.Hom (B.obj k) Y)))
          (V.tensorMap (A.map j k) (fam.app k)) := by
      rw [← V.tensor_comp, V.id_comp]
    rw [hsp, ← V.comp_assoc (V.braiding (E.Hom (A.obj j) (B.obj k)) (E.Hom (B.obj k) Y)).hom]
    rw [← V.comp_assoc (V.braiding (E.Hom (A.obj j) (B.obj k)) (E.Hom (B.obj k) Y)).hom]
    rw [V.braiding_nat (@postComp V E (A.obj j) (A.obj k) (B.obj k) (τ.app k)) (V.id (E.Hom (B.obj k) Y))]
    rw [V.comp_assoc (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (@postComp V E (A.obj j) (A.obj k) (B.obj k) (τ.app k)))]
    rw [V.comp_assoc (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (@postComp V E (A.obj j) (A.obj k) (B.obj k) (τ.app k)))]
    rw [← V.comp_assoc (E.comp (A.obj j) (B.obj k) Y)]
    -- Now: `E.comp (A j) (B k) Y ∘ (id ⊗ postComp (τ.app k)) = E.comp (A j) (A k) Y ∘ (preComp (τ.app k) ⊗ id)`
    have hpc : V.comp (E.comp (A.obj j) (B.obj k) Y)
        (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (@postComp V E (A.obj j) (A.obj k) (B.obj k) (τ.app k))) =
        V.comp (E.comp (A.obj j) (A.obj k) Y)
          (V.tensorMap (@preComp V E (A.obj k) (B.obj k) Y (τ.app k)) (V.id (E.Hom (A.obj j) (A.obj k)))) := by
      unfold postComp preComp
      have h1 : V.tensorMap (V.id (E.Hom (B.obj k) Y))
          (V.comp (E.comp (A.obj j) (A.obj k) (B.obj k)) (V.comp (V.tensorMap (τ.app k) (V.id (E.Hom (A.obj j) (A.obj k)))) (V.leftUnitor (E.Hom (A.obj j) (A.obj k))).inv)) =
          V.comp (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (E.comp (A.obj j) (A.obj k) (B.obj k)))
            (V.comp (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (V.tensorMap (τ.app k) (V.id (E.Hom (A.obj j) (A.obj k)))))
              (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (V.leftUnitor (E.Hom (A.obj j) (A.obj k))).inv)) := by
        rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.id_comp]
      have h2 : V.tensorMap (V.comp (E.comp (A.obj k) (B.obj k) Y)
          (V.comp (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (τ.app k)) (V.rightUnitor (E.Hom (B.obj k) Y)).inv))
          (V.id (E.Hom (A.obj j) (A.obj k))) =
          V.comp (V.tensorMap (E.comp (A.obj k) (B.obj k) Y) (V.id (E.Hom (A.obj j) (A.obj k))))
            (V.comp (V.tensorMap (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (τ.app k)) (V.id (E.Hom (A.obj j) (A.obj k))))
              (V.tensorMap (V.rightUnitor (E.Hom (B.obj k) Y)).inv (V.id (E.Hom (A.obj j) (A.obj k))))) := by
        rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.id_comp]
      rw [h1, h2, ← V.comp_assoc (E.comp (A.obj j) (B.obj k) Y), ← E.comp_assoc (A.obj j) (A.obj k) (B.obj k) Y]
      rw [V.comp_assoc (E.comp (A.obj j) (A.obj k) Y)]
      congr 1
      rw [V.comp_assoc (V.tensorMap (E.comp (A.obj k) (B.obj k) Y) (V.id (E.Hom (A.obj j) (A.obj k))))]
      congr 1
      rw [← V.comp_assoc (V.assoc (E.Hom (B.obj k) Y) (E.Hom (A.obj k) (B.obj k)) (E.Hom (A.obj j) (A.obj k))).inv]
      rw [assoc_inv_nat V (V.id (E.Hom (B.obj k) Y)) (τ.app k) (V.id (E.Hom (A.obj j) (A.obj k)))]
      rw [V.comp_assoc]
      congr 1
      apply iso_comp_cancel_left (V.assoc (E.Hom (B.obj k) Y) V.unitObj (E.Hom (A.obj j) (A.obj k)))
      rw [← V.comp_assoc, (V.assoc _ _ _).hom_inv, V.id_comp]
      have ht1 : V.comp (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (V.leftUnitor (E.Hom (A.obj j) (A.obj k))).hom)
          (V.comp (V.assoc (E.Hom (B.obj k) Y) V.unitObj (E.Hom (A.obj j) (A.obj k))).hom
            (V.tensorMap (V.rightUnitor (E.Hom (B.obj k) Y)).inv (V.id (E.Hom (A.obj j) (A.obj k))))) =
          V.id (V.tensorObj (E.Hom (B.obj k) Y) (E.Hom (A.obj j) (A.obj k))) := by
        rw [← V.comp_assoc, V.triangle, ← V.tensor_comp, (V.rightUnitor _).hom_inv, V.id_comp, V.tensor_id]
      have ht2 := congrArg (V.comp (V.tensorMap (V.id (E.Hom (B.obj k) Y)) (V.leftUnitor (E.Hom (A.obj j) (A.obj k))).inv)) ht1
      rw [← V.comp_assoc, ← V.tensor_comp, V.id_comp, (V.leftUnitor _).inv_hom, V.tensor_id, V.id_comp, V.comp_id] at ht2
      exact ht2.symm
    rw [hpc, V.comp_assoc (E.comp (A.obj j) (A.obj k) Y)]
    congr 1
    rw [← V.comp_assoc (V.tensorMap (preComp E (τ.app k)) _)]
    rw [← V.comp_assoc (V.tensorMap (preComp E (τ.app k)) _)]
    rw [← V.braiding_nat (V.id (E.Hom (A.obj j) (A.obj k))) (preComp E (τ.app k))]
    rw [V.comp_assoc (V.braiding (E.Hom (A.obj j) (A.obj k)) (E.Hom (A.obj k) Y)).hom]
    rw [V.comp_assoc (V.braiding (E.Hom (A.obj j) (A.obj k)) (E.Hom (A.obj k) Y)).hom]
    congr 1
    rw [← V.tensor_comp, V.id_comp]

private def colimNatMap {V : SymMonCat.{u}} {J E : VCat V} {W : VWeight V J}
    {A B : VFunctor J E} (colimA : VWeightedColimit W A) (colimB : VWeightedColimit W B)
    (τ : VNatTrans A B) : V.Hom V.unitObj (E.Hom colimA.colimObj colimB.colimObj) :=
  (colimA.equiv V.unitObj colimB.colimObj).symm
    (preCompFamily τ V.unitObj colimB.colimObj (colimB.equiv V.unitObj colimB.colimObj (E.id colimB.colimObj)))

private theorem colimNatMap_spec {V : SymMonCat.{u}} {J E : VCat V} {W : VWeight V J}
    {A B : VFunctor J E} (colimA : VWeightedColimit W A) (colimB : VWeightedColimit W B)
    (τ : VNatTrans A B) (X : V.Obj) (Y : E.Obj)
    (h : V.Hom X (E.Hom colimB.colimObj Y)) (j : J.Obj) :
    (colimA.equiv X Y (V.comp (@preComp V E colimA.colimObj colimB.colimObj Y (colimNatMap colimA colimB τ)) h)).app j =
    V.comp (@preComp V E (A.obj j) (B.obj j) Y (τ.app j)) ((colimB.equiv X Y h).app j) := by
  let u : V.Hom X (V.tensorObj (E.Hom colimB.colimObj Y) V.unitObj) :=
    V.comp (V.tensorMap h (V.id V.unitObj)) (V.rightUnitor X).inv
  have hu : V.comp (V.comp (E.comp colimA.colimObj colimB.colimObj Y)
      (V.tensorMap (V.id (E.Hom colimB.colimObj Y)) (colimNatMap colimA colimB τ))) u =
      V.comp (@preComp V E colimA.colimObj colimB.colimObj Y (colimNatMap colimA colimB τ)) h := by
    unfold preComp
    rw [V.comp_assoc (E.comp colimA.colimObj colimB.colimObj Y), V.comp_assoc (E.comp colimA.colimObj colimB.colimObj Y)]
    congr 1
    dsimp only [u]
    rw [← V.comp_assoc (V.tensorMap (V.id (E.Hom colimB.colimObj Y)) (colimNatMap colimA colimB τ))]
    rw [← V.tensor_comp, V.id_comp, V.comp_id]
    rw [V.comp_assoc (V.tensorMap (V.id (E.Hom colimB.colimObj Y)) (colimNatMap colimA colimB τ))]
    rw [rightUnitor_inv_nat V h, ← V.comp_assoc, ← V.tensor_comp, V.id_comp, V.comp_id]
  rw [← hu, colimA.nat_X Y u _ j, colimA.nat_B V.unitObj (colimNatMap colimA colimB τ) j]
  dsimp only [colimNatMap]
  rw [(colimA.equiv V.unitObj colimB.colimObj).apply_symm_apply]
  dsimp only [preCompFamily]
  rw [colim_unit_formula colimB X Y h j]
  rw [← V.comp_assoc (preComp E (τ.app j)), preComp_comp_C E (τ.app j)]
  rw [V.comp_assoc (E.comp (A.obj j) colimB.colimObj Y), V.comp_assoc (E.comp (A.obj j) colimB.colimObj Y)]
  congr 1
  dsimp only [u]
  rw [← V.id_comp (V.id (W.obj j)), V.tensor_comp]
  rw [V.comp_assoc (V.tensorMap (V.id (E.Hom colimB.colimObj Y)) _)]
  rw [← V.comp_assoc (V.assoc (E.Hom colimB.colimObj Y) V.unitObj (W.obj j)).hom]
  rw [V.assoc_nat h (V.id V.unitObj) (V.id (W.obj j))]
  rw [← V.comp_assoc (V.tensorMap (V.id (E.Hom colimB.colimObj Y)) _)]
  rw [← V.comp_assoc (V.tensorMap (V.id (E.Hom colimB.colimObj Y)) _), ← V.tensor_comp, V.id_comp]
  rw [V.tensor_id, V.comp_id, V.comp_assoc, V.id_comp]
  rw [← V.comp_assoc (V.tensorMap (V.id (E.Hom colimB.colimObj Y)) _), ← V.tensor_comp, V.id_comp]

private theorem incl_postComp {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {A B D : VAlg M} (g : V.Hom V.unitObj (EM.Hom B D)) :
    V.comp (EM.incl A D) (@postComp V EM.toVCat A B D g) =
    V.comp (@postComp V C A.carrier B.carrier D.carrier (V.comp (EM.incl B D) g)) (EM.incl A B) :=
  functor_postComp EM.forget g

private theorem incl_postComp_comp {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {A B D : VAlg M} {X : V.Obj} (g : V.Hom V.unitObj (EM.Hom B D)) (u : V.Hom X (EM.Hom A B)) :
    V.comp (EM.incl A D) (V.comp (@postComp V EM.toVCat A B D g) u) =
    V.comp (@postComp V C A.carrier B.carrier D.carrier (V.comp (EM.incl B D) g)) (V.comp (EM.incl A B) u) := by
  erw [← V.comp_assoc, incl_postComp EM g, V.comp_assoc]
  rfl

private theorem incl_preComp {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {A B D : VAlg M} (f : V.Hom V.unitObj (EM.Hom A B)) :
    V.comp (EM.incl A D) (@preComp V EM.toVCat A B D f) =
    V.comp (@preComp V C A.carrier B.carrier D.carrier (V.comp (EM.incl A B) f)) (EM.incl B D) :=
  functor_preComp EM.forget f

private theorem incl_preComp_comp {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {A B D : VAlg M} {X : V.Obj} (f : V.Hom V.unitObj (EM.Hom A B)) (u : V.Hom X (EM.Hom B D)) :
    V.comp (EM.incl A D) (V.comp (@preComp V EM.toVCat A B D f) u) =
    V.comp (@preComp V C A.carrier B.carrier D.carrier (V.comp (EM.incl A B) f)) (V.comp (EM.incl B D) u) := by
  erw [← V.comp_assoc, incl_preComp EM f, V.comp_assoc]
  rfl

private theorem incl_uComp {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {A B D : VAlg M} (g : V.Hom V.unitObj (EM.Hom B D)) (f : V.Hom V.unitObj (EM.Hom A B)) :
    V.comp (EM.incl A D) (uComp EM.toVCat g f) =
    uComp C (V.comp (EM.incl B D) g) (V.comp (EM.incl A B) f) :=
  functor_uComp EM.forget g f

private def d0Nat {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} (D : VFunctor J EM.toVCat) :
    VNatTrans (compVFunctor (freeVFunctor EM) (compVFunctor M.T (compVFunctor EM.forget D)))
              (compVFunctor (freeVFunctor EM) (compVFunctor EM.forget D)) where
  app j := V.comp (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) (freeObj M (D.obj j).carrier)).inv
    (C.id (M.T.obj (D.obj j).carrier))
  nat j k := by
    apply eqData_monic (EM.eqData (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj k).carrier))
    have hincl_app : ∀ (i : J.Obj),
        V.comp (EM.incl (freeObj M (M.T.obj (D.obj i).carrier)) (freeObj M (D.obj i).carrier))
          (V.comp (freeForgetHomIso EM (M.T.obj (D.obj i).carrier) (freeObj M (D.obj i).carrier)).inv
            (C.id (M.T.obj (D.obj i).carrier))) = M.mu.app (D.obj i).carrier := by
      intro i
      dsimp only [freeForgetHomIso]
      rw [← V.comp_assoc, (EM.eqData _ _).lift_fac, V.comp_assoc, M.T.map_id]
      exact uComp_id_right C (M.mu.app (D.obj i).carrier)
    dsimp only [compVFunctor, VEMCat.forget, freeVFunctor]
    erw [incl_postComp_comp EM, incl_preComp_comp EM]
    erw [hincl_app k, hincl_app j]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    have hmn := M.mu.nat (D.obj j).carrier (D.obj k).carrier
    change V.comp (postComp C (M.mu.app (D.obj k).carrier))
        (V.comp (M.T.map (M.T.obj (D.obj j).carrier) (M.T.obj (D.obj k).carrier))
          (M.T.map (D.obj j).carrier (D.obj k).carrier)) =
      V.comp (preComp C (M.mu.app (D.obj j).carrier)) (M.T.map (D.obj j).carrier (D.obj k).carrier) at hmn
    erw [← V.comp_assoc (M.T.map (M.T.obj (D.obj j).carrier) (M.T.obj (D.obj k).carrier)),
      ← V.comp_assoc (postComp C (M.mu.app (D.obj k).carrier)), hmn, V.comp_assoc]
    rfl

private def d1Nat {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} (D : VFunctor J EM.toVCat) :
    VNatTrans (compVFunctor (freeVFunctor EM) (compVFunctor M.T (compVFunctor EM.forget D)))
              (compVFunctor (freeVFunctor EM) (compVFunctor EM.forget D)) where
  app j := V.comp ((freeVFunctor EM).map (M.T.obj (D.obj j).carrier) (D.obj j).carrier) (D.obj j).act
  nat j k := by
    apply eqData_monic (EM.eqData (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj k).carrier))
    dsimp only [compVFunctor, VEMCat.forget, freeVFunctor]
    erw [incl_postComp_comp EM, incl_preComp_comp EM]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    rw [← V.comp_assoc (postComp C _), ← functor_postComp M.T (D.obj k).act]
    rw [← V.comp_assoc (preComp C _), ← functor_preComp M.T (D.obj j).act]
    rw [V.comp_assoc (M.T.map _ _), V.comp_assoc (M.T.map _ _)]
    congr 1
    erw [← V.comp_assoc (postComp C (D.obj k).act),
      ← V.comp_assoc (V.comp (postComp C (D.obj k).act) _),
      (EM.eqData (D.obj j) (D.obj k)).fork, V.comp_assoc]

private def sNat {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} (D : VFunctor J EM.toVCat) :
    VNatTrans (compVFunctor (freeVFunctor EM) (compVFunctor EM.forget D))
              (compVFunctor (freeVFunctor EM) (compVFunctor M.T (compVFunctor EM.forget D))) where
  app j := V.comp ((freeVFunctor EM).map (D.obj j).carrier (M.T.obj (D.obj j).carrier)) (M.eta.app (D.obj j).carrier)
  nat j k := by
    apply eqData_monic (EM.eqData (freeObj M (D.obj j).carrier) (freeObj M (M.T.obj (D.obj k).carrier)))
    dsimp only [compVFunctor, VEMCat.forget, freeVFunctor]
    erw [incl_postComp_comp EM, incl_preComp_comp EM]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
    let ηj : V.Hom V.unitObj (C.Hom (D.obj j).carrier (M.T.obj (D.obj j).carrier)) := M.eta.app (D.obj j).carrier
    let ηk : V.Hom V.unitObj (C.Hom (D.obj k).carrier (M.T.obj (D.obj k).carrier)) := M.eta.app (D.obj k).carrier
    change V.comp (postComp C (V.comp (M.T.map (D.obj k).carrier (M.T.obj (D.obj k).carrier)) ηk))
        (V.comp (M.T.map (D.obj j).carrier (D.obj k).carrier) (V.comp (EM.incl (D.obj j) (D.obj k)) (D.map j k))) =
      V.comp (preComp C (V.comp (M.T.map (D.obj j).carrier (M.T.obj (D.obj j).carrier)) ηj))
        (V.comp (M.T.map (M.T.obj (D.obj j).carrier) (M.T.obj (D.obj k).carrier))
          (V.comp (M.T.map (D.obj j).carrier (D.obj k).carrier) (V.comp (EM.incl (D.obj j) (D.obj k)) (D.map j k))))
    rw [← V.comp_assoc (postComp C _), ← functor_postComp M.T ηk]
    rw [← V.comp_assoc (preComp C _), ← functor_preComp M.T ηj]
    rw [V.comp_assoc (M.T.map _ _), V.comp_assoc (M.T.map _ _)]
    congr 1
    have hen : V.comp (postComp C ηk) (V.id (C.Hom (D.obj j).carrier (D.obj k).carrier)) =
        V.comp (preComp C ηj) (M.T.map (D.obj j).carrier (D.obj k).carrier) :=
      M.eta.nat (D.obj j).carrier (D.obj k).carrier
    rw [V.comp_id] at hen
    rw [← V.comp_assoc (preComp C ηj), ← hen]

private theorem d0_adj_eq {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} (D : VFunctor J EM.toVCat) (j : J.Obj) (B : VAlg M) :
    V.comp (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom
      (V.comp (@preComp V EM.toVCat (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier) B ((d0Nat EM D).app j))
        (freeForgetHomIso EM (D.obj j).carrier B).inv) =
    V.comp (@postComp V C (M.T.obj (D.obj j).carrier) (M.T.obj B.carrier) B.carrier B.act)
      (M.T.map (D.obj j).carrier B.carrier) := by
  have hincl : V.comp (EM.incl (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier)) ((d0Nat EM D).app j) =
      M.mu.app (D.obj j).carrier := by
    dsimp only [d0Nat, freeForgetHomIso]
    change V.comp (EM.incl _ _) (V.comp ((EM.eqData _ _).lift _ _) (C.id _)) = _
    rw [← V.comp_assoc, (EM.eqData _ _).lift_fac, V.comp_assoc, M.T.map_id]
    exact uComp_id_right C (M.mu.app (D.obj j).carrier)
  let ηTA : V.Hom V.unitObj (C.Hom (M.T.obj (D.obj j).carrier) (M.T.obj (M.T.obj (D.obj j).carrier))) :=
    M.eta.app (M.T.obj (D.obj j).carrier)
  let μA : V.Hom V.unitObj (C.Hom (M.T.obj (M.T.obj (D.obj j).carrier)) (M.T.obj (D.obj j).carrier)) :=
    M.mu.app (D.obj j).carrier
  change V.comp (V.comp (preComp C ηTA) (EM.incl (freeObj M (M.T.obj (D.obj j).carrier)) B))
      (V.comp (@preComp V EM.toVCat (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier) B ((d0Nat EM D).app j))
        (freeForgetHomIso EM (D.obj j).carrier B).inv) = _
  erw [V.comp_assoc (preComp C ηTA), ← V.comp_assoc (EM.incl _ B), incl_preComp EM]
  rw [hincl]
  erw [V.comp_assoc (preComp C _)]
  dsimp only [freeForgetHomIso]
  erw [(EM.eqData (freeObj M (D.obj j).carrier) B).lift_fac]
  erw [← V.comp_assoc (preComp C ηTA), preComp_comp]
  have hml : uComp C μA ηTA = C.id (M.T.obj (D.obj j).carrier) := M.mu_eta_left (D.obj j).carrier
  rw [hml, preComp_id, V.id_comp]

private theorem d1_adj_eq {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} (D : VFunctor J EM.toVCat) (j : J.Obj) (B : VAlg M) :
    V.comp (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom
      (V.comp (@preComp V EM.toVCat (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier) B ((d1Nat EM D).app j))
        (freeForgetHomIso EM (D.obj j).carrier B).inv) =
    @preComp V C (M.T.obj (D.obj j).carrier) (D.obj j).carrier B.carrier (D.obj j).act := by
  have hincl : V.comp (EM.incl (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier)) ((d1Nat EM D).app j) =
      V.comp (M.T.map (M.T.obj (D.obj j).carrier) (D.obj j).carrier) (D.obj j).act := by
    dsimp only [d1Nat, freeVFunctor]
    change V.comp (EM.incl _ _) (V.comp ((EM.eqData _ _).lift _ _) (D.obj j).act) = _
    rw [← V.comp_assoc, (EM.eqData _ _).lift_fac]
  let ηTA : V.Hom V.unitObj (C.Hom (M.T.obj (D.obj j).carrier) (M.T.obj (M.T.obj (D.obj j).carrier))) :=
    M.eta.app (M.T.obj (D.obj j).carrier)
  let ηA : V.Hom V.unitObj (C.Hom (D.obj j).carrier (M.T.obj (D.obj j).carrier)) :=
    M.eta.app (D.obj j).carrier
  let ηB : V.Hom V.unitObj (C.Hom B.carrier (M.T.obj B.carrier)) :=
    M.eta.app B.carrier
  change V.comp (V.comp (preComp C ηTA) (EM.incl (freeObj M (M.T.obj (D.obj j).carrier)) B))
      (V.comp (@preComp V EM.toVCat (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier) B ((d1Nat EM D).app j))
        (freeForgetHomIso EM (D.obj j).carrier B).inv) = _
  erw [V.comp_assoc (preComp C ηTA), ← V.comp_assoc (EM.incl _ B), incl_preComp EM]
  rw [hincl]
  erw [V.comp_assoc (preComp C _)]
  dsimp only [freeForgetHomIso]
  erw [(EM.eqData (freeObj M (D.obj j).carrier) B).lift_fac]
  rw [← V.comp_assoc (preComp C ηTA), preComp_comp]
  have heta_act : uComp C (V.comp (M.T.map (M.T.obj (D.obj j).carrier) (D.obj j).carrier) (D.obj j).act) ηTA =
      uComp C ηA (D.obj j).act := by
    rw [uComp_eq_preComp C _ ηTA]
    have hen : V.comp (postComp C ηA) (V.id (C.Hom (M.T.obj (D.obj j).carrier) (D.obj j).carrier)) =
        V.comp (preComp C ηTA) (M.T.map (M.T.obj (D.obj j).carrier) (D.obj j).carrier) :=
      M.eta.nat (M.T.obj (D.obj j).carrier) (D.obj j).carrier
    rw [V.comp_id] at hen
    rw [← V.comp_assoc, ← hen]
    rfl
  rw [heta_act, ← preComp_comp, V.comp_assoc (preComp C (D.obj j).act)]
  rw [← V.comp_assoc (preComp C ηA), ← postComp_preComp, V.comp_assoc (postComp C B.act)]
  have hen2 : V.comp (postComp C ηB) (V.id (C.Hom (D.obj j).carrier B.carrier)) =
      V.comp (preComp C ηA) (M.T.map (D.obj j).carrier B.carrier) :=
    M.eta.nat (D.obj j).carrier B.carrier
  rw [V.comp_id] at hen2
  rw [← hen2, postComp_comp]
  have hau : uComp C B.act ηB = C.id B.carrier := B.act_unit
  rw [hau, postComp_id, V.comp_id]

private theorem d0_s_id {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} (D : VFunctor J EM.toVCat) (j : J.Obj) :
    uComp EM.toVCat ((d0Nat EM D).app j) ((sNat EM D).app j) = EM.toVCat.id (freeObj M (D.obj j).carrier) := by
  apply eqData_monic (EM.eqData (freeObj M (D.obj j).carrier) (freeObj M (D.obj j).carrier))
  change V.comp (EM.incl (freeObj M (D.obj j).carrier) (freeObj M (D.obj j).carrier))
      (uComp EM.toVCat ((d0Nat EM D).app j) ((sNat EM D).app j)) = V.comp (EM.incl _ _) (EM.id _)
  erw [incl_uComp EM, EM.incl_id]
  dsimp only [d0Nat, sNat, freeForgetHomIso, freeVFunctor, compVFunctor, VEMCat.forget]
  erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac, V.comp_assoc, M.T.map_id]
  have hmu_id : V.comp (postComp C (M.mu.app (D.obj j).carrier)) (C.id (M.T.obj (M.T.obj (D.obj j).carrier))) = M.mu.app (D.obj j).carrier := uComp_id_right C (M.mu.app (D.obj j).carrier)
  erw [hmu_id]
  erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
  exact M.mu_eta_right (D.obj j).carrier

private theorem d1_s_id {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} (D : VFunctor J EM.toVCat) (j : J.Obj) :
    uComp EM.toVCat ((d1Nat EM D).app j) ((sNat EM D).app j) = EM.toVCat.id (freeObj M (D.obj j).carrier) := by
  apply eqData_monic (EM.eqData (freeObj M (D.obj j).carrier) (freeObj M (D.obj j).carrier))
  change V.comp (EM.incl (freeObj M (D.obj j).carrier) (freeObj M (D.obj j).carrier))
      (uComp EM.toVCat ((d1Nat EM D).app j) ((sNat EM D).app j)) = V.comp (EM.incl _ _) (EM.id _)
  erw [incl_uComp EM, EM.incl_id]
  dsimp only [d1Nat, sNat, freeVFunctor, compVFunctor, VEMCat.forget]
  erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
  erw [← V.comp_assoc (EM.incl _ _), (EM.eqData _ _).lift_fac]
  erw [← functor_uComp M.T, (D.obj j).act_unit, M.T.map_id]

private def lintonReflPair {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} {W : VWeight V J} (D : VFunctor J EM.toVCat)
    (colim0 : VWeightedColimit W (compVFunctor EM.forget D))
    (colim1 : VWeightedColimit W (compVFunctor M.T (compVFunctor EM.forget D))) :
    VReflexivePair EM.toVCat :=
  let colimF0 := leftAdjoint_preserves_colimit (freeForgetAdj EM) colim0
  let colimF1 := leftAdjoint_preserves_colimit (freeForgetAdj EM) colim1
  let d₀ := colimNatMap colimF1 colimF0 (d0Nat EM D)
  let d₁ := colimNatMap colimF1 colimF0 (d1Nat EM D)
  let s := colimNatMap colimF0 colimF1 (sNat EM D)
  { src := colimF1.colimObj
    tgt := colimF0.colimObj
    d₀ := d₀
    d₁ := d₁
    s := s
    sec₀ := by
      apply (colimF0.equiv V.unitObj colimF0.colimObj).injective
      apply VWeightedFamily.ext
      intro j
      rw [uComp_eq_preComp EM.toVCat d₀ s]
      rw [colimNatMap_spec colimF0 colimF1 (sNat EM D) V.unitObj colimF0.colimObj d₀ j]
      have hd0 : d₀ = V.comp (@preComp V EM.toVCat colimF1.colimObj colimF0.colimObj colimF0.colimObj d₀) (EM.toVCat.id colimF0.colimObj) := by
        rw [← uComp_eq_preComp, uComp_id_left]
      rw [hd0, colimNatMap_spec colimF1 colimF0 (d0Nat EM D) V.unitObj colimF0.colimObj (EM.toVCat.id colimF0.colimObj) j]
      rw [← V.comp_assoc, preComp_comp]
      change V.comp (@preComp V EM.toVCat _ _ colimF0.colimObj (uComp EM.toVCat ((d0Nat EM D).app j) ((sNat EM D).app j))) _ = _
      erw [d0_s_id EM D j, preComp_id, V.id_comp]
    sec₁ := by
      apply (colimF0.equiv V.unitObj colimF0.colimObj).injective
      apply VWeightedFamily.ext
      intro j
      rw [uComp_eq_preComp EM.toVCat d₁ s]
      rw [colimNatMap_spec colimF0 colimF1 (sNat EM D) V.unitObj colimF0.colimObj d₁ j]
      have hd1 : d₁ = V.comp (@preComp V EM.toVCat colimF1.colimObj colimF0.colimObj colimF0.colimObj d₁) (EM.toVCat.id colimF0.colimObj) := by
        rw [← uComp_eq_preComp, uComp_id_left]
      rw [hd1, colimNatMap_spec colimF1 colimF0 (d1Nat EM D) V.unitObj colimF0.colimObj (EM.toVCat.id colimF0.colimObj) j]
      rw [← V.comp_assoc, preComp_comp]
      change V.comp (@preComp V EM.toVCat _ _ colimF0.colimObj (uComp EM.toVCat ((d1Nat EM D).app j) ((sNat EM D).app j))) _ = _
      erw [d1_s_id EM D j, preComp_id, V.id_comp] }

private def lintonToFam {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} {W : VWeight V J} (D : VFunctor J EM.toVCat)
    (colim0 : VWeightedColimit W (compVFunctor EM.forget D))
    (colim1 : VWeightedColimit W (compVFunctor M.T (compVFunctor EM.forget D)))
    (coeq : VReflexiveCoequalizer (lintonReflPair EM D colim0 colim1))
    (X : V.Obj) (B : VAlg M) (h : V.Hom X (EM.toVCat.Hom coeq.coeqObj B)) :
    VWeightedFamily W D X B :=
  let colimF0 := leftAdjoint_preserves_colimit (freeForgetAdj EM) colim0
  let colimF1 := leftAdjoint_preserves_colimit (freeForgetAdj EM) colim1
  let h0 : V.Hom X (EM.toVCat.Hom colimF0.colimObj B) :=
    V.comp (@preComp V EM.toVCat colimF0.colimObj coeq.coeqObj B coeq.coeqHom) h
  have h0_eq : V.comp (@preComp V EM.toVCat colimF1.colimObj colimF0.colimObj B (lintonReflPair EM D colim0 colim1).d₀) h0 =
      V.comp (@preComp V EM.toVCat colimF1.colimObj colimF0.colimObj B (lintonReflPair EM D colim0 colim1).d₁) h0 := by
    dsimp only [h0]
    rw [← V.comp_assoc, ← V.comp_assoc]
    exact congrArg (fun f => V.comp f h) (coeq.eqData B).fork
  let β0 : (j : J.Obj) → V.Hom (V.tensorObj X (W.obj j)) (C.Hom (D.obj j).carrier B.carrier) :=
    fun j => V.comp (freeForgetHomIso EM (D.obj j).carrier B).hom ((colimF0.equiv X B h0).app j)
  have hβ0_fork : ∀ j,
      V.comp (V.comp (@postComp V C (M.T.obj (D.obj j).carrier) (M.T.obj B.carrier) B.carrier B.act)
        (M.T.map (D.obj j).carrier B.carrier)) (β0 j) =
      V.comp (@preComp V C (M.T.obj (D.obj j).carrier) (D.obj j).carrier B.carrier (D.obj j).act) (β0 j) := by
    intro j
    rw [← d0_adj_eq EM D j B, ← d1_adj_eq EM D j B]
    dsimp only [β0]
    rw [V.comp_assoc (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom]
    rw [V.comp_assoc (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom]
    congr 1
    erw [V.comp_assoc (@preComp V EM.toVCat _ _ B ((d0Nat EM D).app j)),
      V.comp_assoc (@preComp V EM.toVCat _ _ B ((d1Nat EM D).app j)),
      ← V.comp_assoc (freeForgetHomIso EM (D.obj j).carrier B).inv,
      (freeForgetHomIso EM (D.obj j).carrier B).inv_hom, V.id_comp]
    rw [← colimNatMap_spec colimF1 colimF0 (d0Nat EM D) X B h0 j]
    rw [← colimNatMap_spec colimF1 colimF0 (d1Nat EM D) X B h0 j]
    exact congrArg (fun k => (colimF1.equiv X B k).app j) h0_eq
  { app := fun j => (EM.eqData (D.obj j) B).lift (β0 j) (hβ0_fork j)
    nat := fun j k => by
      apply eqData_monic (EM.eqData (D.obj j) B)
      dsimp only [VEMCat.toVCat]
      rw [← V.comp_assoc (EM.incl (D.obj j) B), (EM.eqData (D.obj j) B).lift_fac]
      -- LHS = β0 j ∘ (id_X ⊗ W.act j k) = (colim0.equiv X B.carrier (homIso.hom ∘ h0)).app j ∘ ...
      have hβ0_eq : ∀ i, β0 i = (colim0.equiv X B.carrier (V.comp (freeForgetHomIso EM colim0.colimObj B).hom h0)).app i := by
        intro i
        change V.comp (freeForgetHomIso EM (D.obj i).carrier B).hom
          (V.comp (freeForgetHomIso EM (D.obj i).carrier B).inv
            ((colim0.equiv X B.carrier (V.comp (freeForgetHomIso EM colim0.colimObj B).hom h0)).app i)) = _
        erw [← V.comp_assoc, (freeForgetHomIso EM (D.obj i).carrier B).hom_inv, V.id_comp]
      rw [hβ0_eq j]
      have hnat0 := (colim0.equiv X B.carrier (V.comp (freeForgetHomIso EM colim0.colimObj B).hom h0)).nat j k
      erw [hnat0]
      dsimp only [VEMCat.toVCat, compVFunctor, VEMCat.forget]
      erw [← V.comp_assoc (EM.incl (D.obj j) B), EM.incl_comp]
      erw [V.comp_assoc (C.comp (D.obj j).carrier (D.obj k).carrier B.carrier)]
      congr 1
      rw [← V.comp_assoc (V.tensorMap (EM.incl (D.obj k) B) (EM.incl (D.obj j) (D.obj k)))]
      rw [← V.braiding_nat (EM.incl (D.obj j) (D.obj k)) (EM.incl (D.obj k) B)]
      rw [V.comp_assoc (V.braiding (C.Hom (D.obj j).carrier (D.obj k).carrier) (C.Hom (D.obj k).carrier B.carrier)).hom]
      congr 1
      erw [← V.comp_assoc (V.tensorMap (EM.incl (D.obj j) (D.obj k)) (EM.incl (D.obj k) B)),
        ← V.tensor_comp, (EM.eqData (D.obj k) B).lift_fac, hβ0_eq k]
      rfl }

private def lintonFromFam {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} {W : VWeight V J} (D : VFunctor J EM.toVCat)
    (colim0 : VWeightedColimit W (compVFunctor EM.forget D))
    (colim1 : VWeightedColimit W (compVFunctor M.T (compVFunctor EM.forget D)))
    (coeq : VReflexiveCoequalizer (lintonReflPair EM D colim0 colim1))
    (X : V.Obj) (B : VAlg M) (fam : VWeightedFamily W D X B) :
    V.Hom X (EM.Hom coeq.coeqObj B) :=
  let colimF0 := leftAdjoint_preserves_colimit (freeForgetAdj EM) colim0
  let colimF1 := leftAdjoint_preserves_colimit (freeForgetAdj EM) colim1
  let fam0 : VWeightedFamily W (compVFunctor EM.forget D) X B.carrier :=
    { app := fun j => V.comp (EM.incl (D.obj j) B) (fam.app j)
      nat := fun j k => by
        erw [V.comp_assoc (EM.incl (D.obj j) B), fam.nat j k]
        dsimp only [VEMCat.toVCat, compVFunctor, VEMCat.forget]
        erw [← V.comp_assoc (EM.incl (D.obj j) B), EM.incl_comp]
        rw [V.comp_assoc (C.comp (D.obj j).carrier (D.obj k).carrier B.carrier)]
        congr 1
        rw [← V.comp_assoc (V.tensorMap (EM.incl (D.obj k) B) (EM.incl (D.obj j) (D.obj k)))]
        rw [← V.braiding_nat (EM.incl (D.obj j) (D.obj k)) (EM.incl (D.obj k) B)]
        rw [V.comp_assoc (V.braiding (C.Hom (D.obj j).carrier (D.obj k).carrier) (C.Hom (D.obj k).carrier B.carrier)).hom]
        congr 1
        rw [← V.comp_assoc (V.tensorMap (EM.incl (D.obj j) (D.obj k)) (EM.incl (D.obj k) B)), ← V.tensor_comp] }
  let h0 : V.Hom X (EM.toVCat.Hom colimF0.colimObj B) :=
    V.comp (freeForgetHomIso EM colim0.colimObj B).inv ((colim0.equiv X B.carrier).symm fam0)
  have hh0_fork :
      V.comp (@preComp V EM.toVCat colimF1.colimObj colimF0.colimObj B (lintonReflPair EM D colim0 colim1).d₀) h0 =
      V.comp (@preComp V EM.toVCat colimF1.colimObj colimF0.colimObj B (lintonReflPair EM D colim0 colim1).d₁) h0 := by
    apply (colimF1.equiv X B).injective
    apply VWeightedFamily.ext
    intro j
    dsimp only [lintonReflPair]
    rw [colimNatMap_spec colimF1 colimF0 (d0Nat EM D) X B h0 j]
    rw [colimNatMap_spec colimF1 colimF0 (d1Nat EM D) X B h0 j]
    apply iso_comp_cancel_left (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B)
    have happ0 : (colimF0.equiv X B h0).app j =
        V.comp (freeForgetHomIso EM (D.obj j).carrier B).inv (fam0.app j) := by
      change V.comp (freeForgetHomIso EM (D.obj j).carrier B).inv
        ((colim0.equiv X B.carrier (V.comp (freeForgetHomIso EM colim0.colimObj B).hom h0)).app j) = _
      dsimp only [h0]
      erw [← V.comp_assoc, (freeForgetHomIso EM colim0.colimObj B).hom_inv, V.id_comp,
        (colim0.equiv X B.carrier).apply_symm_apply]
    rw [happ0]
    have h0_step : V.comp (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom
        (V.comp (@preComp V EM.toVCat (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier) B ((d0Nat EM D).app j))
          (V.comp (freeForgetHomIso EM (D.obj j).carrier B).inv (fam0.app j))) =
        V.comp (V.comp (@postComp V C (M.T.obj (D.obj j).carrier) (M.T.obj B.carrier) B.carrier B.act)
          (M.T.map (D.obj j).carrier B.carrier)) (fam0.app j) := by
      erw [← V.comp_assoc (@preComp V EM.toVCat _ _ B ((d0Nat EM D).app j)),
        ← V.comp_assoc (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom]
      exact congrArg (fun f => V.comp f (fam0.app j)) (d0_adj_eq EM D j B)
    have h1_step : V.comp (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom
        (V.comp (@preComp V EM.toVCat (freeObj M (M.T.obj (D.obj j).carrier)) (freeObj M (D.obj j).carrier) B ((d1Nat EM D).app j))
          (V.comp (freeForgetHomIso EM (D.obj j).carrier B).inv (fam0.app j))) =
        V.comp (@preComp V C (M.T.obj (D.obj j).carrier) (D.obj j).carrier B.carrier (D.obj j).act) (fam0.app j) := by
      erw [← V.comp_assoc (@preComp V EM.toVCat _ _ B ((d1Nat EM D).app j)),
        ← V.comp_assoc (freeForgetHomIso EM (M.T.obj (D.obj j).carrier) B).hom]
      exact congrArg (fun f => V.comp f (fam0.app j)) (d1_adj_eq EM D j B)
    erw [h0_step, h1_step]
    dsimp only [fam0]
    erw [← V.comp_assoc, ← V.comp_assoc, (EM.eqData (D.obj j) B).fork]
  (coeq.eqData B).lift h0 hh0_fork

private def enriched_linton_colimit {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M)
    {J : VCat V} {W : VWeight V J} (D : VFunctor J EM.toVCat)
    (colim0 : VWeightedColimit W (compVFunctor EM.forget D))
    (colim1 : VWeightedColimit W (compVFunctor M.T (compVFunctor EM.forget D)))
    (coeq : VReflexiveCoequalizer (lintonReflPair EM D colim0 colim1)) :
    VWeightedColimit W D where
  colimObj := coeq.coeqObj
  equiv X B :=
    { toFun := lintonToFam EM D colim0 colim1 coeq X B
      invFun := lintonFromFam EM D colim0 colim1 coeq X B
      left_inv := fun h => by
        apply eqData_monic (coeq.eqData B)
        dsimp only [lintonFromFam]
        erw [(coeq.eqData B).lift_fac]
        apply iso_comp_cancel_left (freeForgetHomIso EM colim0.colimObj B)
        erw [← V.comp_assoc, (freeForgetHomIso EM colim0.colimObj B).hom_inv, V.id_comp]
        apply (colim0.equiv X B.carrier).injective
        erw [(colim0.equiv X B.carrier).apply_symm_apply]
        apply VWeightedFamily.ext
        intro j
        dsimp only [lintonToFam]
        erw [(EM.eqData (D.obj j) B).lift_fac]
        dsimp only [leftAdjoint_preserves_colimit, leftAdjoint_equiv, leftAdjoint_toFam, freeForgetAdj]
        erw [← V.comp_assoc, (freeForgetHomIso EM (D.obj j).carrier B).hom_inv, V.id_comp]
        rfl
      right_inv := fun fam => by
        apply VWeightedFamily.ext
        intro j
        apply eqData_monic (EM.eqData (D.obj j) B)
        dsimp only [lintonToFam, lintonFromFam]
        erw [(EM.eqData (D.obj j) B).lift_fac]
        erw [(coeq.eqData B).lift_fac]
        dsimp only [leftAdjoint_preserves_colimit, leftAdjoint_equiv, leftAdjoint_toFam, freeForgetAdj]
        erw [← V.comp_assoc, (freeForgetHomIso EM (D.obj j).carrier B).hom_inv, V.id_comp]
        erw [← V.comp_assoc, (freeForgetHomIso EM colim0.colimObj B).hom_inv, V.id_comp]
        erw [(colim0.equiv X B.carrier).apply_symm_apply]
        rfl }
  nat_X {X' X} B u h j := by
    apply eqData_monic (EM.eqData (D.obj j) B)
    have hβ : ∀ (Y : V.Obj) (k : V.Hom Y (EM.toVCat.Hom coeq.coeqObj B)),
        V.comp (EM.incl (D.obj j) B) ((lintonToFam EM D colim0 colim1 coeq Y B k).app j) =
        (colim0.equiv Y B.carrier (V.comp (freeForgetHomIso EM colim0.colimObj B).hom
          (V.comp (@preComp V EM.toVCat (freeObj M colim0.colimObj) coeq.coeqObj B coeq.coeqHom) k))).app j := by
      intro Y k
      dsimp only [lintonToFam]
      erw [(EM.eqData (D.obj j) B).lift_fac]
      dsimp only [leftAdjoint_preserves_colimit, leftAdjoint_equiv, leftAdjoint_toFam, freeForgetAdj]
      erw [← V.comp_assoc, (freeForgetHomIso EM (D.obj j).carrier B).hom_inv, V.id_comp]
      rfl
    erw [hβ X' (V.comp h u), ← V.comp_assoc (EM.incl (D.obj j) B), hβ X h]
    erw [← V.comp_assoc (@preComp V EM.toVCat (freeObj M colim0.colimObj) coeq.coeqObj B coeq.coeqHom),
      ← V.comp_assoc (freeForgetHomIso EM colim0.colimObj B).hom]
    exact colim0.nat_X B.carrier u _ j
  nat_B X {B B'} h j := by
    apply eqData_monic (EM.eqData (D.obj j) B')
    erw [(EM.eqData (D.obj j) B').lift_fac]
    dsimp only [leftAdjoint_preserves_colimit, leftAdjoint_equiv, leftAdjoint_toFam, freeForgetAdj]
    erw [← V.comp_assoc, (freeForgetHomIso EM (D.obj j).carrier B').hom_inv, V.id_comp]
    -- Show LHS equals `C.comp (D j) B B' ∘ (EM.incl B B' ⊗ (EM.incl (D j) B ∘ app)) ∘ α`
    have hpre : V.comp (@preComp V EM.toVCat (freeObj M colim0.colimObj) coeq.coeqObj B' coeq.coeqHom)
        (V.comp (EM.comp coeq.coeqObj B B') (V.tensorMap (V.id (EM.Hom B B')) h)) =
        V.comp (EM.comp (freeObj M colim0.colimObj) B B')
          (V.tensorMap (V.id (EM.Hom B B')) (V.comp (@preComp V EM.toVCat (freeObj M colim0.colimObj) coeq.coeqObj B coeq.coeqHom) h)) := by
      erw [← V.comp_assoc, preComp_comp_C EM.toVCat coeq.coeqHom, V.comp_assoc, ← V.tensor_comp, V.id_comp]; rfl
    erw [hpre]
    have hnr := freeForget_nat_right EM colim0.colimObj (B := B) (B' := B')
    have hnat : V.comp (freeForgetHomIso EM colim0.colimObj B').hom
        (V.comp (EM.comp (freeObj M colim0.colimObj) B B')
          (V.tensorMap (V.id (EM.Hom B B')) (V.comp (@preComp V EM.toVCat (freeObj M colim0.colimObj) coeq.coeqObj B coeq.coeqHom) h))) =
        V.comp (V.comp (C.comp colim0.colimObj B.carrier B'.carrier)
          (V.tensorMap (V.id (C.Hom B.carrier B'.carrier))
            (V.comp (freeForgetHomIso EM colim0.colimObj B).hom (V.comp (@preComp V EM.toVCat (freeObj M colim0.colimObj) coeq.coeqObj B coeq.coeqHom) h))))
          (V.tensorMap (EM.incl B B') (V.id X)) := by
      erw [← V.comp_assoc, ← hnr, V.comp_assoc, V.comp_assoc, ← V.tensor_comp, V.comp_id]
      erw [V.comp_assoc (C.comp colim0.colimObj B.carrier B'.carrier), ← V.tensor_comp, V.id_comp, V.comp_id]
    erw [hnat, colim0.nat_X B'.carrier (V.tensorMap (EM.incl B B') (V.id X)) _ j]
    erw [colim0.nat_B X _ j]
    dsimp only [VEMCat.toVCat, compVFunctor, VEMCat.forget, Equiv.coe_fn_mk]
    erw [← V.comp_assoc (EM.incl (D.obj j) B'), EM.incl_comp]
    erw [V.comp_assoc (C.comp (D.obj j).carrier B.carrier B'.carrier), V.comp_assoc (C.comp (D.obj j).carrier B.carrier B'.carrier)]
    congr 1
    erw [← V.comp_assoc (V.tensorMap (EM.incl B B') (EM.incl (D.obj j) B)), ← V.tensor_comp, V.comp_id]
    erw [(EM.eqData (D.obj j) B).lift_fac]
    dsimp only [Equiv.coe_fn_mk]
    dsimp only [leftAdjoint_preserves_colimit, leftAdjoint_equiv, leftAdjoint_toFam, freeForgetAdj]
    erw [← V.comp_assoc (freeForgetHomIso EM (D.obj j).carrier B).hom, (freeForgetHomIso EM (D.obj j).carrier B).hom_inv, V.id_comp]
    rw [V.comp_assoc (V.tensorMap (V.id (C.Hom B.carrier B'.carrier)) _)]
    rw [V.assoc_nat (EM.incl B B') (V.id X) (V.id (W.obj j))]
    rw [← V.comp_assoc (V.tensorMap (V.id (C.Hom B.carrier B'.carrier)) _), ← V.tensor_comp, V.id_comp, V.tensor_id, V.comp_id]
    rfl


/-!
## Section 4: Parts (2b) & (3) — Conical Reflexive Coequalizers from Unit Copowers & `V = Set`
-/

private def isoSymm {C : SmallCat.{u}} {A B : C.Obj} (e : CatIso C A B) : CatIso C B A where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private theorem leftUnitor_braiding (V : SymMonCat.{u}) (A : V.Obj) :
    V.comp (V.leftUnitor A).hom (V.braiding A V.unitObj).hom = (V.rightUnitor A).hom := by
  let f : V.Hom (V.tensorObj A V.unitObj) A := V.comp (V.leftUnitor A).hom (V.braiding A V.unitObj).hom
  let hf_iso : CatIso V.toSmallCat (V.tensorObj A V.unitObj) A :=
    { hom := f
      inv := V.comp (V.braiding V.unitObj A).hom (V.leftUnitor A).inv
      hom_inv := by
        dsimp only [f]
        rw [V.comp_assoc, ← V.comp_assoc (V.braiding A V.unitObj).hom, V.braiding_symm, V.id_comp, (V.leftUnitor A).hom_inv]
      inv_hom := by
        dsimp only [f]
        rw [V.comp_assoc, ← V.comp_assoc (V.leftUnitor A).inv, (V.leftUnitor A).inv_hom, V.id_comp, V.braiding_symm] }
  have hhex := V.hexagon A V.unitObj V.unitObj
  have h1 := congrArg (V.comp (V.comp (V.leftUnitor A).hom (V.leftUnitor (V.tensorObj V.unitObj A)).hom)) hhex
  have hlhs : V.comp (V.comp (V.leftUnitor A).hom (V.leftUnitor (V.tensorObj V.unitObj A)).hom)
      (V.comp (V.assoc V.unitObj V.unitObj A).hom
        (V.comp (V.braiding A (V.tensorObj V.unitObj V.unitObj)).hom (V.assoc A V.unitObj V.unitObj).hom)) =
      V.comp f (V.tensorMap (V.rightUnitor A).hom (V.id V.unitObj)) := by
    rw [V.comp_assoc (V.leftUnitor A).hom, ← V.comp_assoc (V.leftUnitor (V.tensorObj V.unitObj A)).hom]
    rw [leftUnitor_tensor V V.unitObj A]
    rw [← V.comp_assoc (V.tensorMap (V.leftUnitor V.unitObj).hom (V.id A))]
    rw [← V.braiding_nat (V.id A) (V.leftUnitor V.unitObj).hom]
    rw [V.comp_assoc (V.braiding A V.unitObj).hom, V.triangle A V.unitObj, ← V.comp_assoc (V.leftUnitor A).hom]
  have hrhs : V.comp (V.comp (V.leftUnitor A).hom (V.leftUnitor (V.tensorObj V.unitObj A)).hom)
      (V.comp (V.tensorMap (V.id V.unitObj) (V.braiding A V.unitObj).hom)
        (V.comp (V.assoc V.unitObj A V.unitObj).hom (V.tensorMap (V.braiding A V.unitObj).hom (V.id V.unitObj)))) =
      V.comp f (V.tensorMap f (V.id V.unitObj)) := by
    rw [V.comp_assoc (V.leftUnitor A).hom, ← V.comp_assoc (V.leftUnitor (V.tensorObj V.unitObj A)).hom]
    rw [V.leftUnitor_nat (V.braiding A V.unitObj).hom]
    rw [V.comp_assoc (V.braiding A V.unitObj).hom, ← V.comp_assoc (V.leftUnitor (V.tensorObj A V.unitObj)).hom]
    rw [leftUnitor_tensor V A V.unitObj]
    rw [← V.tensor_comp, V.id_comp, ← V.comp_assoc (V.leftUnitor A).hom]
  rw [hlhs, hrhs] at h1
  have h2 : V.tensorMap (V.rightUnitor A).hom (V.id V.unitObj) = V.tensorMap f (V.id V.unitObj) :=
    iso_comp_cancel_left hf_iso h1
  have h3 := congrArg (V.comp (V.rightUnitor A).hom) h2
  rw [V.rightUnitor_nat (V.rightUnitor A).hom, V.rightUnitor_nat f] at h3
  exact (iso_comp_cancel_right (V.rightUnitor (V.tensorObj A V.unitObj)) h3).symm

private theorem rightUnitor_braiding (V : SymMonCat.{u}) (A : V.Obj) :
    V.comp (V.rightUnitor A).hom (V.braiding V.unitObj A).hom = (V.leftUnitor A).hom := by
  rw [← leftUnitor_braiding V A, V.comp_assoc, V.braiding_symm, V.comp_id]

private theorem braiding_unit_unit (V : SymMonCat.{u}) :
    (V.braiding V.unitObj V.unitObj).hom = V.id (V.tensorObj V.unitObj V.unitObj) := by
  apply iso_comp_cancel_left (V.leftUnitor V.unitObj)
  rw [leftUnitor_braiding, V.comp_id, leftUnitor_unit_eq_rightUnitor_unit]

private theorem leftUnitor_unit_inv_eq_rightUnitor_unit_inv (V : SymMonCat.{u}) :
    (V.leftUnitor V.unitObj).inv = (V.rightUnitor V.unitObj).inv := by
  apply iso_comp_cancel_left (V.leftUnitor V.unitObj)
  rw [(V.leftUnitor V.unitObj).hom_inv, leftUnitor_unit_eq_rightUnitor_unit, (V.rightUnitor V.unitObj).hom_inv]

private def copowElim {V : SymMonCat.{u}} (huc : HasUnitCopowers V) (α : Type 0)
    {X Y : V.Obj} (f : α → V.Hom X Y) : V.Hom (V.tensorObj X (huc.copow α)) Y :=
  (huc.equiv α X Y).symm f

private theorem copowElim_spec {V : SymMonCat.{u}} (huc : HasUnitCopowers V) (α : Type 0)
    {X Y : V.Obj} (f : α → V.Hom X Y) (a : α) :
    huc.equiv α X Y (copowElim huc α f) a = f a := by
  dsimp only [copowElim]
  exact congrFun ((huc.equiv α X Y).apply_symm_apply f) a

private theorem copowExt {V : SymMonCat.{u}} (huc : HasUnitCopowers V) (α : Type 0)
    {X Y : V.Obj} {g h : V.Hom (V.tensorObj X (huc.copow α)) Y}
    (heq : ∀ a : α,
      V.comp g (V.comp (V.tensorMap (V.id X) (huc.inj α a)) (V.rightUnitor X).inv) =
      V.comp h (V.comp (V.tensorMap (V.id X) (huc.inj α a)) (V.rightUnitor X).inv)) : g = h := by
  apply (huc.equiv α X Y).injective
  funext a
  rw [huc.equiv_apply, huc.equiv_apply]
  exact heq a

private def copowElim1 {V : SymMonCat.{u}} (huc : HasUnitCopowers V) (α : Type 0)
    {Y : V.Obj} (f : α → V.Hom V.unitObj Y) : V.Hom (huc.copow α) Y :=
  V.comp (copowElim huc α f) (V.leftUnitor (huc.copow α)).inv

private theorem copowElim1_inj {V : SymMonCat.{u}} (huc : HasUnitCopowers V) (α : Type 0)
    {Y : V.Obj} (f : α → V.Hom V.unitObj Y) (a : α) :
    V.comp (copowElim1 huc α f) (huc.inj α a) = f a := by
  dsimp only [copowElim1]
  rw [V.comp_assoc, leftUnitor_inv_nat V (huc.inj α a), leftUnitor_unit_inv_eq_rightUnitor_unit_inv V]
  rw [← huc.equiv_apply α V.unitObj Y (copowElim huc α f) a]
  exact copowElim_spec huc α f a

private def copowPEmptyElim {V : SymMonCat.{u}} (huc : HasUnitCopowers V) (X Y : V.Obj) :
    V.Hom (V.tensorObj X (huc.copow PEmpty)) Y :=
  copowElim huc PEmpty PEmpty.elim

private theorem copowPEmpty_uniq_right {V : SymMonCat.{u}} (huc : HasUnitCopowers V)
    {X Y : V.Obj} (g h : V.Hom (V.tensorObj X (huc.copow PEmpty)) Y) : g = h :=
  copowExt huc PEmpty (fun a => PEmpty.elim a)

private theorem copowPEmpty_uniq_left {V : SymMonCat.{u}} (huc : HasUnitCopowers V)
    {X Y : V.Obj} (g h : V.Hom (V.tensorObj (huc.copow PEmpty) X) Y) : g = h := by
  apply iso_comp_cancel_right (V.braiding X (huc.copow PEmpty))
  exact copowPEmpty_uniq_right huc _ _

private theorem copowPEmpty_uniq_mid {V : SymMonCat.{u}} (huc : HasUnitCopowers V)
    {X Z Y : V.Obj} (g h : V.Hom (V.tensorObj (V.tensorObj X (huc.copow PEmpty)) Z) Y) : g = h := by
  apply iso_comp_cancel_right (V.braiding Z (V.tensorObj X (huc.copow PEmpty)))
  apply iso_comp_cancel_right (V.assoc Z X (huc.copow PEmpty))
  exact copowPEmpty_uniq_right huc _ _

private theorem copowPEmpty_uniq_left2 {V : SymMonCat.{u}} (huc : HasUnitCopowers V)
    {X Z Y : V.Obj} (g h : V.Hom (V.tensorObj (V.tensorObj (huc.copow PEmpty) X) Z) Y) : g = h := by
  apply iso_comp_cancel_right (isoSymm (V.assoc (huc.copow PEmpty) X Z))
  exact copowPEmpty_uniq_left huc _ _

private theorem copowPEmpty_uniq_r3 {V : SymMonCat.{u}} (huc : HasUnitCopowers V)
    {A B Y : V.Obj} (g h : V.Hom (V.tensorObj A (V.tensorObj B (huc.copow PEmpty))) Y) : g = h := by
  apply iso_comp_cancel_right (V.assoc A B (huc.copow PEmpty))
  exact copowPEmpty_uniq_right huc _ _

private theorem copowPEmpty_uniq_r2 {V : SymMonCat.{u}} (huc : HasUnitCopowers V)
    {A C Y : V.Obj} (g h : V.Hom (V.tensorObj A (V.tensorObj (huc.copow PEmpty) C)) Y) : g = h := by
  apply iso_comp_cancel_right (V.assoc A (huc.copow PEmpty) C)
  exact copowPEmpty_uniq_mid huc _ _

private def parHomObj {V : SymMonCat.{u}} (huc : HasUnitCopowers V) : Bool → Bool → V.Obj
  | false, false => V.unitObj
  | true, true => V.unitObj
  | false, true => huc.copow Bool
  | true, false => huc.copow PEmpty

private def parCompMap {V : SymMonCat.{u}} (huc : HasUnitCopowers V) :
    (a b c : Bool) → V.Hom (V.tensorObj (parHomObj huc b c) (parHomObj huc a b)) (parHomObj huc a c)
  | false, false, false => (V.leftUnitor V.unitObj).hom
  | false, false, true => (V.rightUnitor (huc.copow Bool)).hom
  | false, true, true => (V.leftUnitor (huc.copow Bool)).hom
  | true, true, true => (V.leftUnitor V.unitObj).hom
  | false, true, false => V.comp (copowPEmptyElim huc (huc.copow Bool) V.unitObj)
      (V.braiding (huc.copow PEmpty) (huc.copow Bool)).hom
  | true, false, false => copowPEmptyElim huc V.unitObj (huc.copow PEmpty)
  | true, false, true => copowPEmptyElim huc (huc.copow Bool) V.unitObj
  | true, true, false => V.comp (copowPEmptyElim huc V.unitObj (huc.copow PEmpty))
      (V.braiding (huc.copow PEmpty) V.unitObj).hom

private def parVCat {V : SymMonCat.{u}} (huc : HasUnitCopowers V) : VCat V where
  Obj := ULift.{u} Bool
  Hom a b := parHomObj huc a.down b.down
  id a := match a.down with
    | false => V.id V.unitObj
    | true => V.id V.unitObj
  comp a b c := parCompMap huc a.down b.down c.down
  id_comp a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    cases a <;> cases b
    · dsimp only [parHomObj, parCompMap]; rw [V.tensor_id, V.comp_id]
    · dsimp only [parHomObj, parCompMap]; rw [V.tensor_id, V.comp_id]
    · exact copowPEmpty_uniq_right huc _ _
    · dsimp only [parHomObj, parCompMap]; rw [V.tensor_id, V.comp_id]
  comp_id a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    cases a <;> cases b
    · dsimp only [parHomObj, parCompMap]; rw [V.tensor_id, V.comp_id, leftUnitor_unit_eq_rightUnitor_unit]
    · dsimp only [parHomObj, parCompMap]; rw [V.tensor_id, V.comp_id]
    · exact copowPEmpty_uniq_left huc _ _
    · dsimp only [parHomObj, parCompMap]; rw [V.tensor_id, V.comp_id, leftUnitor_unit_eq_rightUnitor_unit]
  comp_assoc a b c d := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; rcases d with ⟨d⟩
    cases a <;> cases b <;> cases c <;> cases d
    · -- f f f f
      dsimp only [parHomObj, parCompMap]
      rw [leftUnitor_unit_eq_rightUnitor_unit V, ← V.triangle V.unitObj V.unitObj]
      rw [V.comp_assoc, (V.assoc V.unitObj V.unitObj V.unitObj).hom_inv, V.comp_id, leftUnitor_unit_eq_rightUnitor_unit V]
    · -- f f f t
      dsimp only [parHomObj, parCompMap]
      rw [← V.triangle (huc.copow Bool) V.unitObj, V.comp_assoc, (V.assoc (huc.copow Bool) V.unitObj V.unitObj).hom_inv, V.comp_id]
    · -- f f t f
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_left huc _ _
    · -- f f t t
      dsimp only [parHomObj, parCompMap]
      rw [← V.comp_assoc (V.rightUnitor (huc.copow Bool)).hom, V.rightUnitor_nat (V.leftUnitor (huc.copow Bool)).hom]
      rw [V.comp_assoc (V.leftUnitor (huc.copow Bool)).hom, ← rightUnitor_tensor V V.unitObj (huc.copow Bool)]
      rw [← V.comp_assoc (V.leftUnitor (huc.copow Bool)).hom, V.leftUnitor_nat (V.rightUnitor (huc.copow Bool)).hom]
      rw [V.comp_assoc, V.comp_assoc, (V.assoc V.unitObj (huc.copow Bool) V.unitObj).hom_inv, V.comp_id]
      exact V.leftUnitor_nat (V.rightUnitor (huc.copow Bool)).hom
    · -- f t f f
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r2 huc _ _
    · -- f t f t
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r2 huc _ _
    · -- f t t f
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_left huc _ _
    · -- f t t t
      dsimp only [parHomObj, parCompMap]
      rw [V.leftUnitor_nat (V.leftUnitor (huc.copow Bool)).hom]
      rw [← leftUnitor_tensor V V.unitObj (huc.copow Bool), V.comp_assoc, (V.assoc V.unitObj V.unitObj (huc.copow Bool)).hom_inv, V.comp_id]
    · -- t f f f
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r3 huc _ _
    · -- t f f t
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r3 huc _ _
    · -- t f t f
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r3 huc _ _
    · -- t f t t
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r3 huc _ _
    · -- t t f f
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r2 huc _ _
    · -- t t f t
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_r2 huc _ _
    · -- t t t f
      dsimp only [parHomObj, parCompMap]; exact copowPEmpty_uniq_left huc _ _
    · -- t t t t
      dsimp only [parHomObj, parCompMap]
      rw [leftUnitor_unit_eq_rightUnitor_unit V, ← V.triangle V.unitObj V.unitObj]
      rw [V.comp_assoc, (V.assoc V.unitObj V.unitObj V.unitObj).hom_inv, V.comp_id, leftUnitor_unit_eq_rightUnitor_unit V]

private def parWeightAct {V : SymMonCat.{u}} (huc : HasUnitCopowers V) :
    (j k : Bool) → V.Hom (V.tensorObj (parHomObj huc j k) V.unitObj) V.unitObj
  | false, false => (V.leftUnitor V.unitObj).hom
  | true, true => (V.leftUnitor V.unitObj).hom
  | false, true => V.comp (copowElim1 huc Bool (fun _ => V.id V.unitObj)) (V.rightUnitor (huc.copow Bool)).hom
  | true, false => V.comp (copowElim1 huc PEmpty PEmpty.elim) (V.rightUnitor (huc.copow PEmpty)).hom

private def parWeight {V : SymMonCat.{u}} (huc : HasUnitCopowers V) : VWeight V (parVCat huc) where
  obj _ := V.unitObj
  act j k := parWeightAct huc j.down k.down
  act_id j := by
    rcases j with ⟨j⟩
    cases j <;>
    · dsimp only [parVCat, parWeightAct]
      erw [V.tensor_id, V.id_comp, (V.leftUnitor V.unitObj).hom_inv]
  act_comp i j k := by
    rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases k with ⟨k⟩
    cases i <;> cases j <;> cases k
    · -- f f f
      dsimp only [parVCat, parHomObj, parCompMap, parWeightAct]
      rw [braiding_unit_unit, V.comp_id, V.triangle V.unitObj V.unitObj, ← leftUnitor_unit_eq_rightUnitor_unit V]
    · -- f f t
      dsimp only [parVCat, parHomObj, parCompMap, parWeightAct]
      rw [rightUnitor_braiding V (huc.copow Bool)]
      rw [← V.comp_assoc (V.leftUnitor V.unitObj).hom, V.leftUnitor_nat (V.comp (copowElim1 huc Bool (fun _ => V.id V.unitObj)) (V.rightUnitor (huc.copow Bool)).hom)]
      rw [V.comp_assoc (copowElim1 huc Bool (fun _ => V.id V.unitObj)),
        V.comp_assoc (copowElim1 huc Bool (fun _ => V.id V.unitObj)) (V.rightUnitor (huc.copow Bool)).hom,
        V.comp_assoc (copowElim1 huc Bool (fun _ => V.id V.unitObj))]
      apply congrArg (V.comp (copowElim1 huc Bool (fun _ => V.id V.unitObj)))
      rw [V.comp_assoc (V.rightUnitor (huc.copow Bool)).hom, leftUnitor_tensor V (huc.copow Bool) V.unitObj]
    · exact copowPEmpty_uniq_mid huc _ _
    · -- f t t
      dsimp only [parVCat, parHomObj, parCompMap, parWeightAct]
      rw [leftUnitor_braiding V (huc.copow Bool)]
      rw [V.comp_assoc (copowElim1 huc Bool (fun _ => V.id V.unitObj)), V.comp_assoc (copowElim1 huc Bool (fun _ => V.id V.unitObj))]
      congr 1
      rw [V.triangle (huc.copow Bool) V.unitObj, V.rightUnitor_nat (V.rightUnitor (huc.copow Bool)).hom]
    · exact copowPEmpty_uniq_left2 huc _ _
    · exact copowPEmpty_uniq_left2 huc _ _
    · exact copowPEmpty_uniq_mid huc _ _
    · -- t t t
      dsimp only [parVCat, parHomObj, parCompMap, parWeightAct]
      rw [braiding_unit_unit, V.comp_id, V.triangle V.unitObj V.unitObj, ← leftUnitor_unit_eq_rightUnitor_unit V]

private def parDiagMap {V : SymMonCat.{u}} (huc : HasUnitCopowers V) {C : VCat V} (P : VReflexivePair C) :
    (a b : Bool) → V.Hom (parHomObj huc a b) (C.Hom (if a then P.tgt else P.src) (if b then P.tgt else P.src))
  | false, false => C.id P.src
  | true, true => C.id P.tgt
  | false, true => copowElim1 huc Bool (fun b => if b then P.d₁ else P.d₀)
  | true, false => copowElim1 huc PEmpty PEmpty.elim

private def parDiag {V : SymMonCat.{u}} (huc : HasUnitCopowers V) {C : VCat V} (P : VReflexivePair C) :
    VFunctor (parVCat huc) C where
  obj a := if a.down then P.tgt else P.src
  map a b := parDiagMap huc P a.down b.down
  map_id a := by
    rcases a with ⟨a⟩
    cases a <;>
    · dsimp only [parVCat, parDiagMap]; exact V.comp_id _
  map_comp a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c
    · -- f f f
      dsimp only [parVCat, parHomObj, parCompMap, parDiagMap]
      have h : V.tensorMap (C.id P.src) (C.id P.src) =
          V.comp (V.tensorMap (C.id P.src) (V.id (C.Hom P.src P.src))) (V.tensorMap (V.id V.unitObj) (C.id P.src)) := by
        rw [← V.tensor_comp, V.comp_id, V.id_comp]
      erw [h, ← V.comp_assoc, C.id_comp, V.leftUnitor_nat (C.id P.src)]
    · -- f f t
      dsimp only [parVCat, parHomObj, parCompMap, parDiagMap]
      have h : V.tensorMap (copowElim1 huc Bool (fun b => if b = true then P.d₁ else P.d₀)) (C.id P.src) =
          V.comp (V.tensorMap (V.id (C.Hom P.src P.tgt)) (C.id P.src))
            (V.tensorMap (copowElim1 huc Bool (fun b => if b = true then P.d₁ else P.d₀)) (V.id V.unitObj)) := by
        rw [← V.tensor_comp, V.id_comp, V.comp_id]
      erw [h, ← V.comp_assoc, C.comp_id, V.rightUnitor_nat]
    · exact copowPEmpty_uniq_left huc _ _
    · -- f t t
      dsimp only [parVCat, parHomObj, parCompMap, parDiagMap]
      have h : V.tensorMap (C.id P.tgt) (copowElim1 huc Bool (fun b => if b = true then P.d₁ else P.d₀)) =
          V.comp (V.tensorMap (C.id P.tgt) (V.id (C.Hom P.src P.tgt)))
            (V.tensorMap (V.id V.unitObj) (copowElim1 huc Bool (fun b => if b = true then P.d₁ else P.d₀))) := by
        rw [← V.tensor_comp, V.comp_id, V.id_comp]
      erw [h, ← V.comp_assoc, C.id_comp, V.leftUnitor_nat]
    · exact copowPEmpty_uniq_right huc _ _
    · exact copowPEmpty_uniq_right huc _ _
    · exact copowPEmpty_uniq_left huc _ _
    · -- t t t
      dsimp only [parVCat, parHomObj, parCompMap, parDiagMap]
      have h : V.tensorMap (C.id P.tgt) (C.id P.tgt) =
          V.comp (V.tensorMap (C.id P.tgt) (V.id (C.Hom P.tgt P.tgt))) (V.tensorMap (V.id V.unitObj) (C.id P.tgt)) := by
        rw [← V.tensor_comp, V.comp_id, V.id_comp]
      erw [h, ← V.comp_assoc, C.id_comp, V.leftUnitor_nat (C.id P.tgt)]

private theorem parFam_fork {V : SymMonCat.{u}} (huc : HasUnitCopowers V) {C : VCat V}
    (P : VReflexivePair C) {X : V.Obj} {B : C.Obj}
    (fam : VWeightedFamily (parWeight huc) (parDiag huc P) X B) (b : Bool) :
    V.comp (fam.app ⟨false⟩) (V.rightUnitor X).inv =
    V.comp (@preComp V C P.src P.tgt B (if b then P.d₁ else P.d₀))
      (V.comp (fam.app ⟨true⟩) (V.rightUnitor X).inv) := by
  have hnat := fam.nat ⟨false⟩ ⟨true⟩
  dsimp only [parWeight, parWeightAct, parDiag, parDiagMap, parVCat, parHomObj] at hnat
  let inj_b : V.Hom V.unitObj (huc.copow Bool) := huc.inj Bool b
  let u : V.Hom X (V.tensorObj X (V.tensorObj (huc.copow Bool) V.unitObj)) :=
    V.comp (V.tensorMap (V.id X) (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv))
      (V.rightUnitor X).inv
  have hcomp := congrArg (fun k => V.comp k u) hnat
  have hlhs : V.comp (V.comp (fam.app ⟨false⟩)
      (V.tensorMap (V.id X) (V.comp (copowElim1 huc Bool (fun _ => V.id V.unitObj)) (V.rightUnitor (huc.copow Bool)).hom))) u =
      V.comp (fam.app ⟨false⟩) (V.rightUnitor X).inv := by
    dsimp only [u]
    rw [V.comp_assoc (fam.app ⟨false⟩), ← V.comp_assoc (V.tensorMap (V.id X) _), ← V.tensor_comp, V.id_comp]
    have h1 : V.comp (V.comp (copowElim1 huc Bool (fun _ => V.id V.unitObj)) (V.rightUnitor (huc.copow Bool)).hom)
        (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv) = V.id V.unitObj := by
      rw [V.comp_assoc (copowElim1 huc Bool _), ← V.comp_assoc (V.rightUnitor (huc.copow Bool)).hom]
      rw [V.rightUnitor_nat inj_b, ← V.comp_assoc (copowElim1 huc Bool _),
        ← V.comp_assoc (copowElim1 huc Bool _), copowElim1_inj, V.id_comp]
      rw [← leftUnitor_unit_eq_rightUnitor_unit V, (V.leftUnitor V.unitObj).hom_inv]
    erw [h1, V.tensor_id, V.id_comp]
  have hrhs : V.comp (V.comp (C.comp P.src P.tgt B)
      (V.comp (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom
        (V.comp (V.tensorMap (copowElim1 huc Bool (fun b => if b then P.d₁ else P.d₀)) (fam.app ⟨true⟩))
          (V.comp (V.assoc (huc.copow Bool) X V.unitObj).hom
            (V.comp (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj))
              (V.assoc X (huc.copow Bool) V.unitObj).inv))))) u =
      V.comp (@preComp V C P.src P.tgt B (if b then P.d₁ else P.d₀))
        (V.comp (fam.app ⟨true⟩) (V.rightUnitor X).inv) := by
    dsimp only [u, preComp]
    rw [V.comp_assoc (C.comp P.src P.tgt B), V.comp_assoc (C.comp P.src P.tgt B)]
    congr 1
    have hstep1 : V.comp (V.assoc X (huc.copow Bool) V.unitObj).inv
        (V.tensorMap (V.id X) (V.tensorMap inj_b (V.id V.unitObj))) =
        V.comp (V.tensorMap (V.tensorMap (V.id X) inj_b) (V.id V.unitObj))
          (V.assoc X V.unitObj V.unitObj).inv :=
      assoc_inv_nat V (V.id X) inj_b (V.id V.unitObj)
    have hstep2 : V.comp (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj))
        (V.tensorMap (V.tensorMap (V.id X) inj_b) (V.id V.unitObj)) =
        V.comp (V.tensorMap (V.tensorMap inj_b (V.id X)) (V.id V.unitObj))
          (V.tensorMap (V.braiding X V.unitObj).hom (V.id V.unitObj)) := by
      rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.braiding_nat (V.id X) inj_b]
    have hstep3 : V.comp (V.assoc (huc.copow Bool) X V.unitObj).hom
        (V.tensorMap (V.tensorMap inj_b (V.id X)) (V.id V.unitObj)) =
        V.comp (V.tensorMap inj_b (V.tensorMap (V.id X) (V.id V.unitObj)))
          (V.assoc V.unitObj X V.unitObj).hom :=
      V.assoc_nat inj_b (V.id X) (V.id V.unitObj)
    rw [V.comp_assoc (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom]
    erw [V.comp_assoc (V.tensorMap (copowElim1 huc Bool (fun b => if b then P.d₁ else P.d₀)) (fam.app ⟨true⟩))]
    erw [V.comp_assoc (V.assoc (huc.copow Bool) X V.unitObj).hom]
    erw [V.comp_assoc (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj))]
    rw [← V.comp_assoc (V.assoc X (huc.copow Bool) V.unitObj).inv]
    have hu_split : V.tensorMap (V.id X) (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv) =
        V.comp (V.tensorMap (V.id X) (V.tensorMap inj_b (V.id V.unitObj)))
          (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).inv) := by
      rw [← V.tensor_comp, V.id_comp]
    rw [hu_split, ← V.comp_assoc (V.assoc X (huc.copow Bool) V.unitObj).inv, hstep1]
    rw [V.comp_assoc (V.tensorMap (V.tensorMap (V.id X) inj_b) (V.id V.unitObj))]
    rw [← V.comp_assoc (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj)),
      ← V.comp_assoc (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj)), hstep2]
    rw [V.comp_assoc (V.tensorMap (V.tensorMap inj_b (V.id X)) (V.id V.unitObj))]
    rw [← V.comp_assoc (V.assoc (huc.copow Bool) X V.unitObj).hom,
      ← V.comp_assoc (V.assoc (huc.copow Bool) X V.unitObj).hom, hstep3]
    rw [V.tensor_id]
    rw [V.comp_assoc (V.tensorMap inj_b (V.id (V.tensorObj X V.unitObj)))]
    erw [← V.comp_assoc (V.tensorMap (copowElim1 huc Bool (fun b => if b = true then P.d₁ else P.d₀)) (fam.app ⟨true⟩)),
      ← V.comp_assoc (V.tensorMap (copowElim1 huc Bool (fun b => if b = true then P.d₁ else P.d₀)) (fam.app ⟨true⟩)),
      ← V.tensor_comp, V.comp_id, copowElim1_inj]
    erw [← V.comp_assoc (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom,
      ← V.comp_assoc (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom,
      V.braiding_nat (if b then P.d₁ else P.d₀) (fam.app ⟨true⟩),
      V.comp_assoc (V.tensorMap (fam.app ⟨true⟩) (if b then P.d₁ else P.d₀)),
      V.comp_assoc (V.tensorMap (fam.app ⟨true⟩) (if b then P.d₁ else P.d₀))]
    have hfac : V.tensorMap (fam.app ⟨true⟩) (if b then P.d₁ else P.d₀) =
        V.comp (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀))
          (V.tensorMap (fam.app ⟨true⟩) (V.id V.unitObj)) := by
      erw [← V.tensor_comp, V.id_comp, V.comp_id]; rfl
    erw [hfac, V.comp_assoc (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀)),
      V.comp_assoc (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀))]
    apply congrArg (V.comp (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀)))
    erw [← V.comp_assoc (V.rightUnitor (C.Hom P.tgt B)).inv, rightUnitor_inv_nat V (fam.app ⟨true⟩),
      V.comp_assoc (V.tensorMap (fam.app ⟨true⟩) (V.id V.unitObj))]
    apply congrArg (V.comp (V.tensorMap (fam.app ⟨true⟩) (V.id V.unitObj)))
    dsimp only [parWeight]
    apply iso_comp_cancel_left (V.rightUnitor (V.tensorObj X V.unitObj))
    rw [← V.comp_assoc (V.rightUnitor (V.tensorObj X V.unitObj)).hom (V.rightUnitor (V.tensorObj X V.unitObj)).inv,
      (V.rightUnitor (V.tensorObj X V.unitObj)).hom_inv, V.id_comp]
    rw [← V.comp_assoc (V.rightUnitor (V.tensorObj X V.unitObj)).hom,
      ← V.comp_assoc (V.rightUnitor (V.tensorObj X V.unitObj)).hom]
    rw [rightUnitor_braiding V (V.tensorObj X V.unitObj)]
    rw [← V.comp_assoc (V.leftUnitor (V.tensorObj X V.unitObj)).hom, leftUnitor_tensor V X V.unitObj]
    rw [← V.comp_assoc (V.tensorMap (V.leftUnitor X).hom (V.id V.unitObj)), ← V.tensor_comp, V.id_comp]
    rw [leftUnitor_braiding V X]
    rw [← V.comp_assoc (V.tensorMap (V.rightUnitor X).hom (V.id V.unitObj))]
    rw [← V.triangle X V.unitObj, V.comp_assoc (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom)]
    rw [(V.assoc X V.unitObj V.unitObj).hom_inv, V.comp_id, ← V.tensor_comp]
    rw [V.id_comp, (V.leftUnitor V.unitObj).hom_inv, V.tensor_id, V.id_comp]
  erw [hlhs, hrhs] at hcomp
  exact hcomp

private def forkToParFam {V : SymMonCat.{u}} (huc : HasUnitCopowers V) {C : VCat V}
    (P : VReflexivePair C) {X : V.Obj} {B : C.Obj}
    (h : V.Hom X (C.Hom P.tgt B))
    (hh : V.comp (@preComp V C P.src P.tgt B P.d₀) h = V.comp (@preComp V C P.src P.tgt B P.d₁) h) :
    VWeightedFamily (parWeight huc) (parDiag huc P) X B where
  app j := match j with
    | ⟨false⟩ => V.comp (V.comp (@preComp V C P.src P.tgt B P.d₀) h) (V.rightUnitor X).hom
    | ⟨true⟩ => V.comp h (V.rightUnitor X).hom
  nat j k := by
    rcases j with ⟨j⟩; rcases k with ⟨k⟩
    cases j <;> cases k
    · -- f f
      dsimp only [parWeight, parWeightAct, parDiag, parDiagMap, parVCat, parHomObj]
      have hrhs : V.comp (C.comp P.src P.src B)
          (V.comp (V.braiding (C.Hom P.src P.src) (C.Hom P.src B)).hom
            (V.comp (V.tensorMap (C.id P.src) (V.comp (V.comp (preComp C P.d₀) h) (V.rightUnitor X).hom))
              (V.comp (V.assoc V.unitObj X V.unitObj).hom
                (V.comp (V.tensorMap (V.braiding X V.unitObj).hom (V.id V.unitObj))
                  (V.assoc X V.unitObj V.unitObj).inv)))) =
          V.comp (V.comp (preComp C P.d₀) h)
            (V.comp (V.rightUnitor X).hom (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom)) := by
        rw [← V.comp_assoc (V.braiding (C.Hom P.src P.src) (C.Hom P.src B)).hom]
        rw [V.braiding_nat (C.id P.src) (V.comp (V.comp (preComp C P.d₀) h) (V.rightUnitor X).hom)]
        rw [← V.comp_assoc (C.comp P.src P.src B)]
        have hcid : V.comp (C.comp P.src P.src B) (V.tensorMap (V.comp (V.comp (preComp C P.d₀) h) (V.rightUnitor X).hom) (C.id P.src)) =
            V.comp (V.comp (V.comp (preComp C P.d₀) h) (V.rightUnitor X).hom) (V.rightUnitor (V.tensorObj X V.unitObj)).hom := by
          have hs : V.tensorMap (V.comp (V.comp (preComp C P.d₀) h) (V.rightUnitor X).hom) (C.id P.src) =
              V.comp (V.tensorMap (V.id (C.Hom P.src B)) (C.id P.src))
                (V.tensorMap (V.comp (V.comp (preComp C P.d₀) h) (V.rightUnitor X).hom) (V.id V.unitObj)) := by
            rw [← V.tensor_comp, V.id_comp, V.comp_id]
          rw [hs, ← V.comp_assoc, C.comp_id, V.rightUnitor_nat]
        rw [← V.comp_assoc (C.comp P.src P.src B), hcid]
        rw [V.comp_assoc (V.comp (preComp C P.d₀) h), V.comp_assoc (V.comp (preComp C P.d₀) h),
          V.comp_assoc (V.comp (preComp C P.d₀) h)]
        rw [V.comp_assoc (V.rightUnitor X).hom, V.comp_assoc (V.rightUnitor X).hom]
        congr 1; congr 1
        rw [rightUnitor_braiding V (V.tensorObj X V.unitObj)]
        rw [← V.comp_assoc (V.leftUnitor (V.tensorObj X V.unitObj)).hom, leftUnitor_tensor V X V.unitObj]
        rw [← V.comp_assoc (V.tensorMap (V.leftUnitor X).hom (V.id V.unitObj)), ← V.tensor_comp, V.id_comp]
        rw [leftUnitor_braiding V X, ← V.triangle X V.unitObj]
        rw [V.comp_assoc (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom), (V.assoc X V.unitObj V.unitObj).hom_inv, V.comp_id]
      erw [V.comp_assoc (V.comp (preComp C P.d₀) h), hrhs]
    · -- f t
      dsimp only [parWeight, parWeightAct, parDiag, parDiagMap, parVCat, parHomObj]
      let rIso : CatIso V.toSmallCat (V.tensorObj X (huc.copow Bool)) (V.tensorObj X (V.tensorObj (huc.copow Bool) V.unitObj)) :=
        { hom := V.tensorMap (V.id X) (V.rightUnitor (huc.copow Bool)).inv
          inv := V.tensorMap (V.id X) (V.rightUnitor (huc.copow Bool)).hom
          hom_inv := by rw [← V.tensor_comp, V.id_comp, (V.rightUnitor _).inv_hom, V.tensor_id]
          inv_hom := by rw [← V.tensor_comp, V.id_comp, (V.rightUnitor _).hom_inv, V.tensor_id] }
      apply iso_comp_cancel_right rIso
      apply copowExt huc Bool
      intro b
      let inj_b : V.Hom V.unitObj (huc.copow Bool) := huc.inj Bool b
      have hru : V.comp (V.tensorMap (V.id X) (V.rightUnitor (huc.copow Bool)).inv)
          (V.comp (V.tensorMap (V.id X) inj_b) (V.rightUnitor X).inv) =
          V.comp (V.tensorMap (V.id X) (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv))
            (V.rightUnitor X).inv := by
        rw [← V.comp_assoc, ← V.tensor_comp, V.id_comp, rightUnitor_inv_nat V inj_b, leftUnitor_unit_inv_eq_rightUnitor_unit_inv V]
      dsimp only [rIso]
      rw [V.comp_assoc _ (V.tensorMap (V.id X) (V.rightUnitor (huc.copow Bool)).inv),
        V.comp_assoc _ (V.tensorMap (V.id X) (V.rightUnitor (huc.copow Bool)).inv), hru]
      -- LHS simplifies to `preComp C P.d₀ ∘ h`:
      have hlhs : V.comp (V.comp (V.comp (V.comp (@preComp V C P.src P.tgt B P.d₀) h) (V.rightUnitor X).hom)
          (V.tensorMap (V.id X) (V.comp (copowElim1 huc Bool (fun _ => V.id V.unitObj)) (V.rightUnitor (huc.copow Bool)).hom)))
          (V.comp (V.tensorMap (V.id X) (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv))
            (V.rightUnitor X).inv) = V.comp (@preComp V C P.src P.tgt B P.d₀) h := by
        rw [V.comp_assoc (V.comp (V.comp (preComp C P.d₀) h) (V.rightUnitor X).hom)]
        rw [← V.comp_assoc (V.tensorMap (V.id X) _), ← V.tensor_comp, V.id_comp]
        have h1 : V.comp (V.comp (copowElim1 huc Bool (fun _ => V.id V.unitObj)) (V.rightUnitor (huc.copow Bool)).hom)
            (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv) = V.id V.unitObj := by
          rw [V.comp_assoc (copowElim1 huc Bool _), ← V.comp_assoc (V.rightUnitor (huc.copow Bool)).hom]
          rw [V.rightUnitor_nat inj_b, ← V.comp_assoc (copowElim1 huc Bool _),
            ← V.comp_assoc (copowElim1 huc Bool _), copowElim1_inj, V.id_comp]
          rw [← leftUnitor_unit_eq_rightUnitor_unit V, (V.leftUnitor V.unitObj).hom_inv]
        rw [h1, V.tensor_id, V.id_comp, V.comp_assoc, (V.rightUnitor X).hom_inv, V.comp_id]
      -- RHS simplifies to `preComp C (if b then P.d₁ else P.d₀) ∘ h`:
      have hrhs : V.comp (V.comp (C.comp P.src P.tgt B)
          (V.comp (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom
            (V.comp (V.tensorMap (copowElim1 huc Bool (fun b => if b then P.d₁ else P.d₀)) (V.comp h (V.rightUnitor X).hom))
              (V.comp (V.assoc (huc.copow Bool) X V.unitObj).hom
                (V.comp (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj))
                  (V.assoc X (huc.copow Bool) V.unitObj).inv)))))
          (V.comp (V.tensorMap (V.id X) (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv))
            (V.rightUnitor X).inv) =
          V.comp (@preComp V C P.src P.tgt B (if b then P.d₁ else P.d₀)) h := by
        have hstep1 : V.comp (V.assoc X (huc.copow Bool) V.unitObj).inv
            (V.tensorMap (V.id X) (V.tensorMap inj_b (V.id V.unitObj))) =
            V.comp (V.tensorMap (V.tensorMap (V.id X) inj_b) (V.id V.unitObj))
              (V.assoc X V.unitObj V.unitObj).inv :=
          assoc_inv_nat V (V.id X) inj_b (V.id V.unitObj)
        have hstep2 : V.comp (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj))
            (V.tensorMap (V.tensorMap (V.id X) inj_b) (V.id V.unitObj)) =
            V.comp (V.tensorMap (V.tensorMap inj_b (V.id X)) (V.id V.unitObj))
              (V.tensorMap (V.braiding X V.unitObj).hom (V.id V.unitObj)) := by
          rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.braiding_nat (V.id X) inj_b]
        have hstep3 : V.comp (V.assoc (huc.copow Bool) X V.unitObj).hom
            (V.tensorMap (V.tensorMap inj_b (V.id X)) (V.id V.unitObj)) =
            V.comp (V.tensorMap inj_b (V.tensorMap (V.id X) (V.id V.unitObj)))
              (V.assoc V.unitObj X V.unitObj).hom :=
          V.assoc_nat inj_b (V.id X) (V.id V.unitObj)
        dsimp only [preComp]
        rw [V.comp_assoc (C.comp P.src P.tgt B), V.comp_assoc (C.comp P.src P.tgt B)]
        congr 1
        rw [V.comp_assoc (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom]
        rw [V.comp_assoc (V.tensorMap (copowElim1 huc Bool _) (V.comp h (V.rightUnitor X).hom))]
        rw [V.comp_assoc (V.assoc (huc.copow Bool) X V.unitObj).hom]
        rw [V.comp_assoc (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj))]
        rw [← V.comp_assoc (V.assoc X (huc.copow Bool) V.unitObj).inv]
        have hu_split : V.tensorMap (V.id X) (V.comp (V.tensorMap inj_b (V.id V.unitObj)) (V.leftUnitor V.unitObj).inv) =
            V.comp (V.tensorMap (V.id X) (V.tensorMap inj_b (V.id V.unitObj)))
              (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).inv) := by
          rw [← V.tensor_comp, V.id_comp]
        rw [hu_split, ← V.comp_assoc (V.assoc X (huc.copow Bool) V.unitObj).inv, hstep1]
        rw [V.comp_assoc (V.tensorMap (V.tensorMap (V.id X) inj_b) (V.id V.unitObj))]
        rw [← V.comp_assoc (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj)),
          ← V.comp_assoc (V.tensorMap (V.braiding X (huc.copow Bool)).hom (V.id V.unitObj)), hstep2]
        rw [V.comp_assoc (V.tensorMap (V.tensorMap inj_b (V.id X)) (V.id V.unitObj))]
        rw [← V.comp_assoc (V.assoc (huc.copow Bool) X V.unitObj).hom,
          ← V.comp_assoc (V.assoc (huc.copow Bool) X V.unitObj).hom, hstep3]
        rw [V.tensor_id]
        rw [V.comp_assoc (V.tensorMap inj_b (V.id (V.tensorObj X V.unitObj)))]
        rw [← V.comp_assoc (V.tensorMap (copowElim1 huc Bool _) (V.comp h (V.rightUnitor X).hom)),
          ← V.comp_assoc (V.tensorMap (copowElim1 huc Bool _) (V.comp h (V.rightUnitor X).hom)),
          ← V.tensor_comp, V.comp_id, copowElim1_inj]
        erw [← V.comp_assoc (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom,
          ← V.comp_assoc (V.braiding (C.Hom P.src P.tgt) (C.Hom P.tgt B)).hom,
          V.braiding_nat (if b then P.d₁ else P.d₀) (V.comp h (V.rightUnitor X).hom),
          V.comp_assoc (V.tensorMap (V.comp h (V.rightUnitor X).hom) (if b then P.d₁ else P.d₀)),
          V.comp_assoc (V.tensorMap (V.comp h (V.rightUnitor X).hom) (if b then P.d₁ else P.d₀))]
        have hfac : V.tensorMap (V.comp h (V.rightUnitor X).hom) (if b then P.d₁ else P.d₀) =
            V.comp (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀))
              (V.tensorMap (V.comp h (V.rightUnitor X).hom) (V.id V.unitObj)) := by
          rw [← V.tensor_comp, V.id_comp, V.comp_id]
        rw [hfac, V.comp_assoc (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀)),
          V.comp_assoc (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀))]
        apply congrArg (V.comp (V.tensorMap (V.id (C.Hom P.tgt B)) (if b then P.d₁ else P.d₀)))
        have hru_h : V.comp (V.rightUnitor (C.Hom P.tgt B)).inv h =
            V.comp (V.tensorMap (V.comp h (V.rightUnitor X).hom) (V.id V.unitObj))
              (V.comp (V.rightUnitor (V.tensorObj X V.unitObj)).inv (V.rightUnitor X).inv) := by
          rw [← V.comp_assoc (V.tensorMap (V.comp h (V.rightUnitor X).hom) (V.id V.unitObj)),
            ← rightUnitor_inv_nat V (V.comp h (V.rightUnitor X).hom),
            V.comp_assoc (V.rightUnitor (C.Hom P.tgt B)).inv, V.comp_assoc h, (V.rightUnitor X).hom_inv, V.comp_id]
        rw [hru_h]
        apply congrArg (V.comp (V.tensorMap (V.comp h (V.rightUnitor X).hom) (V.id V.unitObj)))
        apply iso_comp_cancel_left (V.rightUnitor (V.tensorObj X V.unitObj))
        rw [← V.comp_assoc (V.rightUnitor (V.tensorObj X V.unitObj)).hom (V.rightUnitor (V.tensorObj X V.unitObj)).inv,
          (V.rightUnitor (V.tensorObj X V.unitObj)).hom_inv, V.id_comp]
        rw [← V.comp_assoc (V.rightUnitor (V.tensorObj X V.unitObj)).hom,
          ← V.comp_assoc (V.rightUnitor (V.tensorObj X V.unitObj)).hom]
        rw [rightUnitor_braiding V (V.tensorObj X V.unitObj)]
        rw [← V.comp_assoc (V.leftUnitor (V.tensorObj X V.unitObj)).hom, leftUnitor_tensor V X V.unitObj]
        rw [← V.comp_assoc (V.tensorMap (V.leftUnitor X).hom (V.id V.unitObj)), ← V.tensor_comp, V.id_comp]
        rw [leftUnitor_braiding V X]
        rw [← V.comp_assoc (V.tensorMap (V.rightUnitor X).hom (V.id V.unitObj))]
        rw [← V.triangle X V.unitObj, V.comp_assoc (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom)]
        rw [(V.assoc X V.unitObj V.unitObj).hom_inv, V.comp_id, ← V.tensor_comp]
        rw [V.id_comp, (V.leftUnitor V.unitObj).hom_inv, V.tensor_id, V.id_comp]
      erw [hlhs, hrhs]
      cases b
      · rfl
      · exact hh
    · -- t f: domain is `X ⊗ (copow PEmpty ⊗ I)`
      dsimp only [parWeight, parWeightAct, parDiag, parDiagMap, parVCat, parHomObj]
      let rIso : CatIso V.toSmallCat (V.tensorObj X (huc.copow PEmpty)) (V.tensorObj X (V.tensorObj (huc.copow PEmpty) V.unitObj)) :=
        { hom := V.tensorMap (V.id X) (V.rightUnitor (huc.copow PEmpty)).inv
          inv := V.tensorMap (V.id X) (V.rightUnitor (huc.copow PEmpty)).hom
          hom_inv := by rw [← V.tensor_comp, V.id_comp, (V.rightUnitor _).inv_hom, V.tensor_id]
          inv_hom := by rw [← V.tensor_comp, V.id_comp, (V.rightUnitor _).hom_inv, V.tensor_id] }
      apply iso_comp_cancel_right rIso
      exact copowPEmpty_uniq_right huc _ _
    · -- t t
      dsimp only [parWeight, parWeightAct, parDiag, parDiagMap, parVCat, parHomObj]
      have hrhs : V.comp (C.comp P.tgt P.tgt B)
          (V.comp (V.braiding (C.Hom P.tgt P.tgt) (C.Hom P.tgt B)).hom
            (V.comp (V.tensorMap (C.id P.tgt) (V.comp h (V.rightUnitor X).hom))
              (V.comp (V.assoc V.unitObj X V.unitObj).hom
                (V.comp (V.tensorMap (V.braiding X V.unitObj).hom (V.id V.unitObj))
                  (V.assoc X V.unitObj V.unitObj).inv)))) =
          V.comp h (V.comp (V.rightUnitor X).hom (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom)) := by
        rw [← V.comp_assoc (V.braiding (C.Hom P.tgt P.tgt) (C.Hom P.tgt B)).hom]
        rw [V.braiding_nat (C.id P.tgt) (V.comp h (V.rightUnitor X).hom)]
        rw [← V.comp_assoc (C.comp P.tgt P.tgt B)]
        have hcid : V.comp (C.comp P.tgt P.tgt B) (V.tensorMap (V.comp h (V.rightUnitor X).hom) (C.id P.tgt)) =
            V.comp (V.comp h (V.rightUnitor X).hom) (V.rightUnitor (V.tensorObj X V.unitObj)).hom := by
          have hs : V.tensorMap (V.comp h (V.rightUnitor X).hom) (C.id P.tgt) =
              V.comp (V.tensorMap (V.id (C.Hom P.tgt B)) (C.id P.tgt))
                (V.tensorMap (V.comp h (V.rightUnitor X).hom) (V.id V.unitObj)) := by
            rw [← V.tensor_comp, V.id_comp, V.comp_id]
          rw [hs, ← V.comp_assoc, C.comp_id, V.rightUnitor_nat]
        rw [← V.comp_assoc (C.comp P.tgt P.tgt B), hcid]
        rw [V.comp_assoc h, V.comp_assoc h, V.comp_assoc h]
        rw [V.comp_assoc (V.rightUnitor X).hom, V.comp_assoc (V.rightUnitor X).hom]
        congr 1; congr 1
        rw [rightUnitor_braiding V (V.tensorObj X V.unitObj)]
        rw [← V.comp_assoc (V.leftUnitor (V.tensorObj X V.unitObj)).hom, leftUnitor_tensor V X V.unitObj]
        rw [← V.comp_assoc (V.tensorMap (V.leftUnitor X).hom (V.id V.unitObj)), ← V.tensor_comp, V.id_comp]
        rw [leftUnitor_braiding V X, ← V.triangle X V.unitObj]
        rw [V.comp_assoc (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom), (V.assoc X V.unitObj V.unitObj).hom_inv, V.comp_id]
      erw [V.comp_assoc h, hrhs]

private def coeq_from_colimit {V : SymMonCat.{u}} (huc : HasUnitCopowers V) {C : VCat V}
    (P : VReflexivePair C) (colim : VWeightedColimit (parWeight huc) (parDiag huc P)) :
    VReflexiveCoequalizer P :=
  let coeqHom : V.Hom V.unitObj (C.Hom P.tgt colim.colimObj) :=
    V.comp ((colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)).app ⟨true⟩) (V.rightUnitor V.unitObj).inv
  have hcoeq_eq : uComp C coeqHom P.d₀ = uComp C coeqHom P.d₁ := by
    rw [uComp_eq_preComp C coeqHom P.d₀, uComp_eq_preComp C coeqHom P.d₁]
    have hf0 := parFam_fork huc P (colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)) false
    have hf1 := parFam_fork huc P (colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)) true
    exact hf0.symm.trans hf1
  have happ_true : ∀ (X : V.Obj) (B : C.Obj) (k : V.Hom X (C.Hom colim.colimObj B)),
      V.comp ((colim.equiv X B k).app ⟨true⟩) (V.rightUnitor X).inv =
      V.comp (@preComp V C P.tgt colim.colimObj B coeqHom) k := by
    intro X B k
    rw [colim_unit_formula colim X B k ⟨true⟩]
    dsimp only [parDiag, parWeight, coeqHom, preComp]
    erw [V.comp_assoc (C.comp P.tgt colim.colimObj B), V.comp_assoc (C.comp P.tgt colim.colimObj B)]
    congr 1
    have hfac : V.tensorMap k ((colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)).app ⟨true⟩) =
        V.comp (V.tensorMap (V.id (C.Hom colim.colimObj B)) ((colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)).app ⟨true⟩))
          (V.tensorMap k (V.id (V.tensorObj V.unitObj V.unitObj))) := by
      erw [← V.tensor_comp, V.id_comp, V.comp_id]; rfl
    have hr1 : V.tensorMap (V.id (C.Hom colim.colimObj B))
        (V.comp ((colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)).app ⟨true⟩) (V.rightUnitor V.unitObj).inv) =
        V.comp (V.tensorMap (V.id (C.Hom colim.colimObj B)) ((colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)).app ⟨true⟩))
          (V.tensorMap (V.id (C.Hom colim.colimObj B)) (V.rightUnitor V.unitObj).inv) := by
      erw [← V.tensor_comp, V.id_comp]
    erw [V.comp_assoc (V.tensorMap k _), hfac, V.comp_assoc (V.tensorMap (V.id (C.Hom colim.colimObj B)) _)]
    erw [V.comp_assoc (V.tensorMap (V.id (C.Hom colim.colimObj B)) _), hr1,
      V.comp_assoc (V.tensorMap (V.id (C.Hom colim.colimObj B)) _)]
    apply congrArg (V.comp (V.tensorMap (V.id (C.Hom colim.colimObj B)) ((colim.equiv V.unitObj colim.colimObj (C.id colim.colimObj)).app ⟨true⟩)))
    erw [rightUnitor_inv_nat V k, ← V.comp_assoc (V.tensorMap (V.id (C.Hom colim.colimObj B)) (V.rightUnitor V.unitObj).inv),
      ← V.tensor_comp, V.id_comp, V.comp_id]
    have hsplit : V.tensorMap k (V.rightUnitor V.unitObj).inv =
        V.comp (V.tensorMap k (V.id (V.tensorObj V.unitObj V.unitObj)))
          (V.tensorMap (V.id X) (V.rightUnitor V.unitObj).inv) := by
      rw [← V.tensor_comp, V.comp_id, V.id_comp]
    rw [hsplit, V.comp_assoc (V.tensorMap k (V.id (V.tensorObj V.unitObj V.unitObj)))]
    apply congrArg (V.comp (V.tensorMap k (V.id (V.tensorObj V.unitObj V.unitObj))))
    -- Pure coherence: `α_{X,I,I} ∘ (ρ_X⁻¹ ⊗ id_I) ∘ ρ_X⁻¹ = (id_X ⊗ ρ_I⁻¹) ∘ ρ_X⁻¹`
    rw [← leftUnitor_unit_inv_eq_rightUnitor_unit_inv V]
    let lIso : CatIso V.toSmallCat (V.tensorObj X (V.tensorObj V.unitObj V.unitObj)) (V.tensorObj X V.unitObj) :=
      { hom := V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom
        inv := V.tensorMap (V.id X) (V.leftUnitor V.unitObj).inv
        hom_inv := by rw [← V.tensor_comp, V.id_comp, (V.leftUnitor V.unitObj).hom_inv, V.tensor_id]
        inv_hom := by rw [← V.tensor_comp, V.id_comp, (V.leftUnitor V.unitObj).inv_hom, V.tensor_id] }
    apply iso_comp_cancel_left lIso
    dsimp only [lIso]
    rw [← V.comp_assoc (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom) (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).inv),
      ← V.tensor_comp, V.id_comp, (V.leftUnitor V.unitObj).hom_inv, V.tensor_id, V.id_comp]
    rw [← V.comp_assoc (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom),
      ← V.comp_assoc (V.tensorMap (V.id X) (V.leftUnitor V.unitObj).hom),
      V.triangle X V.unitObj, ← V.tensor_comp, (V.rightUnitor X).hom_inv, V.id_comp, V.tensor_id, V.id_comp]
  { coeqObj := colim.colimObj
    coeqHom := coeqHom
    coeq_eq := hcoeq_eq
    eqData := fun B =>
      { fork := by
          rw [preComp_comp, preComp_comp, hcoeq_eq]
        lift := fun {X} h hh => (colim.equiv X B).symm (forkToParFam huc P h hh)
        lift_fac := fun {X} h hh => by
          rw [← happ_true X B ((colim.equiv X B).symm (forkToParFam huc P h hh))]
          rw [(colim.equiv X B).apply_symm_apply]
          dsimp only [forkToParFam]
          erw [V.comp_assoc, (V.rightUnitor X).hom_inv, V.comp_id]
        lift_uniq := fun {X} h hh k hk => by
          apply (colim.equiv X B).injective
          rw [(colim.equiv X B).apply_symm_apply]
          apply VWeightedFamily.ext
          intro j
          rcases j with ⟨j⟩
          cases j
          · dsimp only [forkToParFam]
            apply iso_comp_cancel_right (isoSymm (V.rightUnitor X))
            dsimp only [isoSymm]
            erw [V.comp_assoc, (V.rightUnitor X).hom_inv, V.comp_id]
            erw [parFam_fork huc P (colim.equiv X B k) false, happ_true X B k, hk]
            rfl
          · dsimp only [forkToParFam]
            apply iso_comp_cancel_right (isoSymm (V.rightUnitor X))
            dsimp only [isoSymm]
            erw [V.comp_assoc, (V.rightUnitor X).hom_inv, V.comp_id]
            erw [happ_true X B k, hk] } }

private def setHasUnitCopowers : HasUnitCopowers SetMonCat.{u} where
  copow α := ULift.{u} α
  inj _ a := ⟨fun _ => ⟨a⟩⟩
  equiv _ _ _ :=
    { toFun := fun f a => ⟨fun x => f.down (x, ⟨a⟩)⟩
      invFun := fun g => ⟨fun p => (g p.2.down).down p.1⟩
      left_inv := fun f => by cases f; rfl
      right_inv := fun g => by funext a; rfl }
  equiv_apply _ _ _ _ _ := rfl

private theorem VWeight.ext {V : SymMonCat.{u}} {J : VCat V} {W₁ W₂ : VWeight V J}
    (hobj : W₁.obj = W₂.obj)
    (hact : ∀ j k, hobj ▸ W₁.act j k = W₂.act j k) : W₁ = W₂ := by
  cases W₁; cases W₂; dsimp only at hobj hact; subst hobj
  congr 1; funext j k; exact hact j k

private theorem parWeight_eq_constUnitWeight_set :
    parWeight (setHasUnitCopowers.{u}) =
    constUnitWeight SetMonCat.{u} (parVCat setHasUnitCopowers.{u})
      (fun _ => ⟨fun _ => PUnit.unit⟩)
      (fun _ f g => by cases f; cases g; congr 1; funext _; rfl) := by
  apply VWeight.ext rfl
  intro j k
  rcases j with ⟨j⟩; rcases k with ⟨k⟩
  cases j <;> cases k <;> rfl

/-!
## Section 5: Parts (4) & (5) — Non-Degenerate Positive & Negative Witnesses (Constructive, Zero `Classical.choice`)
-/

private def PropMonCat : SymMonCat.{0} where
  Obj := ULift.{0} Prop
  Hom p q := PLift (p.down → q.down)
  id _ := ⟨fun h => h⟩
  comp g f := ⟨fun h => g.down (f.down h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj p q := ⟨p.down ∧ q.down⟩
  tensorMap f g := ⟨fun h => ⟨f.down h.1, g.down h.2⟩⟩
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unitObj := ⟨True⟩
  assoc _ _ _ := ⟨⟨fun h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩⟩, ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩, rfl, rfl⟩
  assoc_nat _ _ _ := rfl
  leftUnitor _ := ⟨⟨fun h => h.2⟩, ⟨fun h => ⟨trivial, h⟩⟩, rfl, rfl⟩
  leftUnitor_nat _ := rfl
  rightUnitor _ := ⟨⟨fun h => h.1⟩, ⟨fun h => ⟨h, trivial⟩⟩, rfl, rfl⟩
  rightUnitor_nat _ := rfl
  braiding _ _ := ⟨⟨fun h => ⟨h.2, h.1⟩⟩, ⟨fun h => ⟨h.2, h.1⟩⟩, rfl, rfl⟩
  braiding_nat _ _ := rfl
  braiding_symm _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  hexagon _ _ _ := rfl

private def propHasUnitCopowers : HasUnitCopowers PropMonCat where
  copow α := ⟨Nonempty α⟩
  inj _ a := ⟨fun _ => ⟨a⟩⟩
  equiv _ _ _ :=
    { toFun := fun f a => ⟨fun hx => f.down ⟨hx, ⟨a⟩⟩⟩
      invFun := fun g => ⟨fun ⟨hx, ⟨a⟩⟩ => (g a).down hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  equiv_apply _ _ _ _ _ := rfl

private def PropPairCat : VCat PropMonCat where
  Obj := ULift.{0} Prop × ULift.{0} Prop
  Hom x y := ⟨(x.1.down → y.1.down) ∧ (x.2.down → y.2.down)⟩
  id _ := ⟨fun _ => ⟨id, id⟩⟩
  comp _ _ _ := ⟨fun h => ⟨fun p => h.1.1 (h.2.1 p), fun q => h.1.2 (h.2.2 q)⟩⟩
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  comp_assoc _ _ _ _ := rfl

private theorem propPairCat_cocomplete : IsVCocomplete PropPairCat := by
  intro J W D
  refine ⟨{
    colimObj := (⟨∃ j : J.Obj, (W.obj j).down ∧ (D.obj j).1.down⟩,
                 ⟨∃ j : J.Obj, (W.obj j).down ∧ (D.obj j).2.down⟩)
    equiv := fun X B =>
      { toFun := fun h =>
          { app := fun j => ⟨fun ⟨hx, hw⟩ => ⟨fun hp => (h.down hx).1 ⟨j, hw, hp⟩, fun hq => (h.down hx).2 ⟨j, hw, hq⟩⟩⟩
            nat := fun _ _ => rfl }
        invFun := fun fam =>
          ⟨fun hx => ⟨fun ⟨j, hw, hp⟩ => ((fam.app j).down ⟨hx, hw⟩).1 hp,
                      fun ⟨j, hw, hq⟩ => ((fam.app j).down ⟨hx, hw⟩).2 hq⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun fam => by apply VWeightedFamily.ext; intro j; rfl }
    nat_X := fun _ _ _ _ => rfl
    nat_B := fun _ _ _ _ _ => rfl }⟩

private def closureMonad : VMonad PropPairCat where
  T :=
    { obj := fun x => (⟨x.1.down ∨ x.2.down⟩, x.2)
      map := fun _ _ => ⟨fun ⟨f1, f2⟩ => ⟨fun h => h.elim (fun p => Or.inl (f1 p)) (fun q => Or.inr (f2 q)), f2⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  eta :=
    { app := fun _ => ⟨fun _ => ⟨Or.inl, id⟩⟩
      nat := fun _ _ => rfl }
  mu :=
    { app := fun _ => ⟨fun _ => ⟨fun h => h.elim id Or.inr, id⟩⟩
      nat := fun _ _ => rfl }
  mu_eta_left _ := rfl
  mu_eta_right _ := rfl
  mu_assoc _ := rfl

private def closureEM : VEMCat closureMonad where
  Hom A B := PropPairCat.Hom A.carrier B.carrier
  id A := PropPairCat.id A.carrier
  comp A B D := PropPairCat.comp A.carrier B.carrier D.carrier
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  comp_assoc _ _ _ _ := rfl
  incl _ _ := PropMonCat.id _
  incl_id _ := rfl
  incl_comp _ _ _ := rfl
  eqData _ _ :=
    { fork := rfl
      lift := fun h _ => h
      lift_fac := fun _ _ => rfl
      lift_uniq := fun h _ u _ => by cases h; cases u; rfl }

private theorem closureEM_hasReflCoeq : HasVReflexiveCoequalizers closureEM.toVCat := by
  intro P
  exact ⟨{
    coeqObj := P.tgt
    coeqHom := closureEM.id P.tgt
    coeq_eq := rfl
    eqData := fun _ =>
      { fork := rfl
        lift := fun h _ => h
        lift_fac := fun _ _ => rfl
        lift_uniq := fun h _ u _ => by cases h; cases u; rfl } }⟩

private def DiscTwoCat : VCat SetMonCat.{0} where
  Obj := ULift.{1} Bool
  Hom a b := PLift (a = b)
  id _ := ⟨fun _ => ⟨rfl⟩⟩
  comp _ _ _ := ⟨fun p => ⟨p.2.down.trans p.1.down⟩⟩
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  comp_assoc _ _ _ _ := rfl

private def idMonadDisc : VMonad DiscTwoCat where
  T := idVFunctor DiscTwoCat
  eta := { app := fun X => DiscTwoCat.id X, nat := fun _ _ => rfl }
  mu := { app := fun X => DiscTwoCat.id X, nat := fun _ _ => rfl }
  mu_eta_left _ := rfl
  mu_eta_right _ := rfl
  mu_assoc _ := rfl

private def idEMDisc : VEMCat idMonadDisc where
  Hom A B := DiscTwoCat.Hom A.carrier B.carrier
  id A := DiscTwoCat.id A.carrier
  comp A B D := DiscTwoCat.comp A.carrier B.carrier D.carrier
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  comp_assoc _ _ _ _ := rfl
  incl _ _ := SetMonCat.id _
  incl_id _ := rfl
  incl_comp _ _ _ := rfl
  eqData _ _ :=
    { fork := rfl
      lift := fun h _ => h
      lift_fac := fun _ _ => rfl
      lift_uniq := fun _ _ _ hk => hk }

private theorem idEMDisc_hasReflCoeq : HasVReflexiveCoequalizers idEMDisc.toVCat := by
  intro P
  have hd_eq : P.d₀ = P.d₁ := by
    cases h0 : P.d₀ with | up f0 =>
    cases h1 : P.d₁ with | up f1 =>
    congr 1; funext x
    cases f0 x; cases f1 x; rfl
  exact ⟨{
    coeqObj := P.tgt
    coeqHom := idEMDisc.id P.tgt
    coeq_eq := by rw [hd_eq]
    eqData := fun _ =>
      { fork := by rw [hd_eq]
        lift := fun h _ => h
        lift_fac := fun _ _ => rfl
        lift_uniq := fun _ _ _ hk => hk } }⟩

private theorem idEMDisc_not_cocomplete : ¬ IsSetCocomplete idEMDisc.toVCat := by
  intro hcc
  let D : VFunctor DiscTwoCat idEMDisc.toVCat :=
    { obj := fun b => ⟨b, DiscTwoCat.id b, rfl, rfl⟩
      map := fun _ _ => SetMonCat.id _
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  rcases hcc DiscTwoCat D with ⟨colim⟩
  let u := colim.equiv PUnit.{1} colim.colimObj (idEMDisc.toVCat.id colim.colimObj)
  have hf : ULift.up false = colim.colimObj.carrier := ((u.app ⟨false⟩).down (PUnit.unit, PUnit.unit)).down
  have ht : ULift.up true = colim.colimObj.carrier := ((u.app ⟨true⟩).down (PUnit.unit, PUnit.unit)).down
  have hft : false = true := congrArg ULift.down (hf.trans ht.symm)
  exact Bool.noConfusion hft

end OMA.P_mo_436694

/-!
## Main Theorem
-/

theorem OMA.solution : type_of% @OMA.S_mo_436694.main := by
  open OMA.S_mo_436694 OMA.P_mo_436694 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Free-Forgetful V-adjunction and preservation of all weighted colimits
    intro V C M EM
    refine ⟨freeVFunctor EM, ⟨freeForgetAdj EM⟩, ?_⟩
    intro J W G ⟨colim⟩
    exact ⟨leftAdjoint_preserves_colimit (freeForgetAdj EM) colim⟩
  · -- (2a) Enriched Linton Theorem (pointwise sufficiency)
    intro V C M EM J W D ⟨colim0⟩ ⟨colim1⟩ hcoeq
    rcases hcoeq (lintonReflPair EM D colim0 colim1) with ⟨coeq⟩
    exact ⟨enriched_linton_colimit EM D colim0 colim1 coeq⟩
  · -- (2b) Enriched Linton Theorem (exact biconditional for nice V)
    intro V huc C M EM hcc
    constructor
    · intro hccEM P
      rcases hccEM (parVCat huc) (parWeight huc) (parDiag huc P) with ⟨colim⟩
      exact ⟨coeq_from_colimit huc P colim⟩
    · intro hcoeq J W D
      rcases hcc J W (compVFunctor EM.forget D) with ⟨colim0⟩
      rcases hcc J W (compVFunctor M.T (compVFunctor EM.forget D)) with ⟨colim1⟩
      rcases hcoeq (lintonReflPair EM D colim0 colim1) with ⟨coeq⟩
      exact ⟨enriched_linton_colimit EM D colim0 colim1 coeq⟩
  · -- (3) Classical Linton Theorem specialization at V = Set
    intro C M EM hcc
    constructor
    · intro hccEM P
      rcases hccEM (parVCat setHasUnitCopowers) (parDiag setHasUnitCopowers P) with ⟨colim⟩
      rw [← parWeight_eq_constUnitWeight_set] at colim
      exact ⟨coeq_from_colimit setHasUnitCopowers P colim⟩
    · intro hcoeq J D
      rcases hcc J (compVFunctor EM.forget D) with ⟨colim0⟩
      rcases hcc J (compVFunctor M.T (compVFunctor EM.forget D)) with ⟨colim1⟩
      rcases hcoeq (lintonReflPair EM D colim0 colim1) with ⟨coeq⟩
      exact ⟨enriched_linton_colimit EM D colim0 colim1 coeq⟩
  · -- (4) Non-degenerate positive witness
    let A : VAlg closureMonad :=
      ⟨(⟨False⟩, ⟨False⟩), ⟨fun _ => ⟨fun h => h.elim id id, id⟩⟩, rfl, rfl⟩
    let B : VAlg closureMonad :=
      ⟨(⟨True⟩, ⟨True⟩), ⟨fun _ => ⟨fun _ => trivial, id⟩⟩, rfl, rfl⟩
    refine ⟨PropMonCat, propHasUnitCopowers, ⟨False⟩, ⟨True⟩,
      PropPairCat, closureMonad, closureEM, (⟨False⟩, ⟨True⟩), A, B, ?_, ?_, ?_,
      propPairCat_cocomplete, closureEM_hasReflCoeq, ?_⟩
    · intro h; exact (congrArg ULift.down h).mpr trivial
    · intro h
      have h1 : (False ∨ True) = False := congrArg (fun p => p.1.down) h
      exact h1.mp (Or.inr trivial)
    · intro h
      have h1 : False = True := congrArg (fun x => x.carrier.1.down) h
      exact h1.mpr trivial
    · intro J W D
      rcases propPairCat_cocomplete J W (compVFunctor closureEM.forget D) with ⟨colim0⟩
      rcases propPairCat_cocomplete J W (compVFunctor closureMonad.T (compVFunctor closureEM.forget D)) with ⟨colim1⟩
      rcases closureEM_hasReflCoeq (lintonReflPair closureEM D colim0 colim1) with ⟨coeq⟩
      exact ⟨enriched_linton_colimit closureEM D colim0 colim1 coeq⟩
  · -- (5) Non-degenerate negative witness
    exact ⟨DiscTwoCat, idMonadDisc, idEMDisc, idEMDisc_hasReflCoeq, idEMDisc_not_cocomplete⟩
