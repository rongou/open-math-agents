import OMAStatements.S_mo_153528
import Mathlib

open OMA.S_mo_153528
open CategoryTheory

namespace OMA.P_mo_153528

variable {R S : Type} [Ring R] [Ring S]

abbrev toC (M : LeftModule R) : ModuleCat R := @ModuleCat.of R _ M.carrier M.add M.mod
abbrev fromC (M : ModuleCat R) : LeftModule R := ⟨M.carrier, M.isAddCommGroup, M.isModule⟩

abbrev catIso {M N : LeftModule R} (i : ModIso M N) : toC M ≅ toC N where
  hom := ModuleCat.ofHom i.toFun
  inv := ModuleCat.ofHom i.invFun
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext i.left_inv)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext i.right_inv)

abbrev modIso {M N : ModuleCat R} (i : M ≅ N) : ModIso (fromC M) (fromC N) where
  toFun := i.hom.hom
  invFun := i.inv.hom
  left_inv x := CategoryTheory.congr_fun i.hom_inv_id x
  right_inv x := CategoryTheory.congr_fun i.inv_hom_id x

abbrev catF (E : ModEquiv R S) : ModuleCat R ⥤ ModuleCat S where
  obj M := toC (E.toFun (fromC M))
  map {M N} f := ModuleCat.ofHom (E.map (M := fromC M) (N := fromC N) f.hom)
  map_id M := ModuleCat.hom_ext (LinearMap.ext (E.map_id (fromC M)))
  map_comp {L M N} f g := ModuleCat.hom_ext (LinearMap.ext (E.map_comp (L := fromC L) (M := fromC M) (N := fromC N) g.hom f.hom))

abbrev catG (E : ModEquiv R S) : ModuleCat S ⥤ ModuleCat R where
  obj M := toC (E.invFun (fromC M))
  map {M N} f := ModuleCat.ofHom (E.invMap (M := fromC M) (N := fromC N) f.hom)
  map_id M := ModuleCat.hom_ext (LinearMap.ext (E.invMap_id (fromC M)))
  map_comp {L M N} f g := ModuleCat.hom_ext (LinearMap.ext (E.invMap_comp (L := fromC L) (M := fromC M) (N := fromC N) g.hom f.hom))

abbrev catE (E : ModEquiv R S) : ModuleCat R ≌ ModuleCat S :=
  CategoryTheory.Equivalence.mk (catF E) (catG E)
    (NatIso.ofComponents (fun M => catIso (E.unit (fromC M))) (by
      intro M N f; exact ModuleCat.hom_ext (LinearMap.ext (E.unit_nat (M := fromC M) (N := fromC N) f.hom)))).symm
    (NatIso.ofComponents (fun M => catIso (E.counit (fromC M))) (by
      intro M N f; exact ModuleCat.hom_ext (LinearMap.ext (E.counit_nat (M := fromC M) (N := fromC N) f.hom))))

def modE (e : ModuleCat R ≌ ModuleCat S) [e.functor.Additive] [e.inverse.Additive] : ModEquiv R S where
  toFun M := fromC (e.functor.obj (toC M))
  invFun M := fromC (e.inverse.obj (toC M))
  map {M N} := (ModuleCat.homAddEquiv (M := e.functor.obj (toC M)) (N := e.functor.obj (toC N))).toAddMonoidHom.comp
    (e.functor.mapAddHom.comp (ModuleCat.homAddEquiv (M := toC M) (N := toC N)).symm.toAddMonoidHom)
  invMap {M N} := (ModuleCat.homAddEquiv (M := e.inverse.obj (toC M)) (N := e.inverse.obj (toC N))).toAddMonoidHom.comp
    (e.inverse.mapAddHom.comp (ModuleCat.homAddEquiv (M := toC M) (N := toC N)).symm.toAddMonoidHom)
  map_id M x := CategoryTheory.congr_fun (e.functor.map_id (toC M)) x
  invMap_id M x := CategoryTheory.congr_fun (e.inverse.map_id (toC M)) x
  map_comp g f x := CategoryTheory.congr_fun (e.functor.map_comp (ModuleCat.ofHom f) (ModuleCat.ofHom g)) x
  invMap_comp g f x := CategoryTheory.congr_fun (e.inverse.map_comp (ModuleCat.ofHom f) (ModuleCat.ofHom g)) x
  unit M := modIso (e.unitIso.symm.app (toC M))
  counit M := modIso (e.counitIso.app (toC M))
  unit_nat f x := CategoryTheory.congr_fun (e.unitIso.inv.naturality (ModuleCat.ofHom f)) x
  counit_nat f x := CategoryTheory.congr_fun (e.counitIso.hom.naturality (ModuleCat.ofHom f)) x

def matE (R : Type) [Ring R] : Mat2 R ≃+* Matrix (Fin 2) (Fin 2) R where
  toFun A := !![A.a11, A.a12; A.a21, A.a22]
  invFun A := ⟨A 0 0, A 0 1, A 1 0, A 1 1⟩
  left_inv A := by cases A; rfl
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' A B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' A B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

def catEndId (R : Type) [Ring R] : EndId R ≃+* End (𝟭 (ModuleCat R)) where
  toFun η := { app := fun M => ModuleCat.ofHom (η.app (fromC M))
               naturality := fun {M N} f => ModuleCat.hom_ext (LinearMap.ext (η.naturality (M := fromC M) (N := fromC N) f.hom)) }
  invFun η := { app := fun M => (η.app (toC M)).hom
                naturality := fun f x => CategoryTheory.congr_fun (η.naturality (ModuleCat.ofHom f)) x }
  left_inv η := by cases η; rfl
  right_inv η := by ext M; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def catEndForget (R : Type) [Ring R] : EndForget R ≃+* End (forget₂ (ModuleCat R) AddCommGrpCat) where
  toFun η := { app := fun M => AddCommGrpCat.ofHom (η.app (fromC M))
               naturality := fun {M N} f => AddCommGrpCat.ext (fun x => η.naturality (M := fromC M) (N := fromC N) f.hom x) }
  invFun η := { app := fun M => (η.app (toC M)).hom
                naturality := fun f x => CategoryTheory.congr_fun (η.naturality (ModuleCat.ofHom f)) x }
  left_inv η := by cases η; rfl
  right_inv η := by cases η; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem id_eval (η : EndId R) (M : LeftModule R) (x : M.carrier) :
    η.app M x = (η.app (regularMod R) 1) • x := by
  have h := η.naturality (M := regularMod R) (N := M) (LinearMap.toSpanSingleton R M.carrier x) (1 : R)
  simpa using h

theorem forget_eval (η : EndForget R) (M : LeftModule R) (x : M.carrier) :
    η.app M x = (η.app (regularMod R) 1) • x := by
  have h := η.naturality (M := regularMod R) (N := M) (LinearMap.toSpanSingleton R M.carrier x) (1 : R)
  simpa using h

theorem id_bij (R : Type) [Ring R] : Function.Bijective (endIdToCenter R) := by
  constructor
  · intro a b h
    have h₀ := congrArg RingCenter.val h
    have he : a.app = b.app := by funext M; ext x; rw [id_eval a M x, id_eval b M x]; exact congrArg (fun r : R => r • x) h₀
    cases a; cases b; congr
  · intro c
    let a : EndId R :=
      { app := fun M =>
          { toFun := fun x => c.val • x
            map_add' := smul_add c.val
            map_smul' := fun r x => by change c.val • (r • x) = r • (c.val • x); rw [← mul_smul, c.comm, mul_smul] }
        naturality := fun f x => (map_smul f c.val x).symm }
    refine ⟨a, ?_⟩
    cases c; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; simp [a, smul_eq_mul]

theorem forget_bij (R : Type) [Ring R] : Function.Bijective (endForgetToRing R) := by
  constructor
  · intro a b h
    have he : a.app = b.app := by funext M; ext x; rw [forget_eval a M x, forget_eval b M x]; exact congrArg (fun r : R => r • x) h
    cases a; cases b; congr
  · intro r
    refine ⟨{ app := fun M => DistribSMul.toAddMonoidHom M.carrier r
              naturality := fun f x => (map_smul f r x).symm }, ?_⟩
    change r * 1 = r; simp

def centerEquiv (R : Type) [CommRing R] : RingCenter R ≃+* R where
  toFun := RingCenter.val
  invFun r := ⟨r, mul_comm r⟩
  left_inv c := by cases c; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def endEquiv {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] (X : C) : End X ≃+* End (F.obj X) where
  __ := (Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd X
  map_add' _ _ := F.map_add

def isoEndEquiv {C : Type*} [Category C] [Preadditive C] {X Y : C}
    (i : X ≅ Y) : End X ≃+* End Y where
  __ := i.conj
  map_add' f g := ((Preadditive.leftComp Y i.inv).comp (Preadditive.rightComp X i.hom)).map_add f g

end OMA.P_mo_153528

open OMA.P_mo_153528

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_153528.main := by
  classical
  refine ⟨id_bij, ?_, ?_, ?_, ?_, forget_bij, ?_⟩
  · intro R S _ _ ⟨E⟩
    let e := catE E
    let F := catF E
    letI : F.IsEquivalence := e.isEquivalence_functor
    letI : F.Additive := F.additive_of_preserves_binary_products
    let a := endEquiv ((Functor.whiskeringRight _ _ _).obj F) (𝟭 (ModuleCat R))
    let b := endEquiv ((Functor.whiskeringLeft _ _ _).obj F) (𝟭 (ModuleCat S))
    let c := a.trans b.symm
    let d := (RingEquiv.ofBijective (endIdToCenter R) (id_bij R)).trans (centerEquiv R)
    let f := (RingEquiv.ofBijective (endIdToCenter S) (id_bij S)).trans (centerEquiv S)
    exact ⟨d.symm.trans ((catEndId R).trans (c.trans ((catEndId S).symm.trans f)))⟩
  · intro R _
    let e := (ModuleCat.matrixEquivalence R (0 : Fin 2)).trans (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (matE R))
    letI : e.functor.Additive := e.functor.additive_of_preserves_binary_products
    letI : e.inverse.Additive := e.inverse.additive_of_preserves_binary_products
    exact ⟨modE e⟩
  · intro R _ _
    refine ⟨fun e => ?_⟩
    let A : Mat2 R := ⟨0, 1, 0, 0⟩
    let B : Mat2 R := ⟨0, 0, 1, 0⟩
    have h : A * B = B * A := by rw [← e.apply_symm_apply A, ← e.apply_symm_apply B, ← map_mul, mul_comm, map_mul]
    have h' := congrArg Mat2.a11 h
    change 0 * 0 + 1 * 1 = 0 * 0 + 0 * 0 at h'
    simp at h'
  · intro R S _ _ E ⟨i⟩
    let e := catE E
    let F := catF E
    letI : F.IsEquivalence := e.isEquivalence_functor
    letI : F.Additive := F.additive_of_preserves_binary_products
    let a := (RingEquiv.moduleEndSelf (R := R)).trans (ModuleCat.endRingEquiv (ModuleCat.of R R)).symm
    let b := (RingEquiv.moduleEndSelf (R := S)).trans (ModuleCat.endRingEquiv (ModuleCat.of S S)).symm
    let j : F.obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
      change toC (E.toFun (regularMod R)) ≅ toC (regularMod S)
      exact catIso i
    let c := (endEquiv F (ModuleCat.of R R)).trans (isoEndEquiv j)
    exact ⟨RingEquiv.unop (a.trans (c.trans b.symm))⟩
  · intro R S _ _ ⟨E⟩
    let e := catE E.toEquiv
    let F := catF E.toEquiv
    letI : F.IsEquivalence := e.isEquivalence_functor
    let U := forget₂ (ModuleCat R) AddCommGrpCat
    let V := forget₂ (ModuleCat S) AddCommGrpCat
    let i : F ⋙ V ≅ U := NatIso.ofComponents
      (fun M => by
        apply AddEquiv.toAddCommGrpIso
        exact E.iso (fromC M)) (by
        intro M N f; apply AddCommGrpCat.ext; intro x
        exact E.iso_nat (M := fromC M) (N := fromC N) f.hom x)
    let a := (catEndForget R).trans (isoEndEquiv i.symm)
    let b := (endEquiv ((Functor.whiskeringLeft _ _ _).obj F) V)
    let d := RingEquiv.ofBijective (endForgetToRing R) (forget_bij R)
    let f := RingEquiv.ofBijective (endForgetToRing S) (forget_bij S)
    exact ⟨d.symm.trans (a.trans (b.symm.trans ((catEndForget S).symm.trans f)))⟩
