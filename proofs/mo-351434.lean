import OMAStatements.S_mo_351434
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Opposites
import Mathlib.Logic.Equiv.Sum

open OMA.S_mo_351434
open CategoryTheory

namespace OMA.P_mo_351434

abbrev O (C : SmallCat) := C.Obj

instance (C : SmallCat) : Category (O C) where
  Hom := C.Hom
  id := C.id
  comp f g := C.comp g f
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc f g h := (C.comp_assoc h g f).symm

abbrev F {C D : SmallCat} (f : CatFunctor C D) : O C ⥤ O D where
  obj := f.obj
  map := f.map
  map_id := f.map_id
  map_comp f' g := f.map_comp g f'

def back {C D : SmallCat} (f : O C ⥤ O D) : CatFunctor C D where
  obj := f.obj
  map := f.map
  map_id := f.map_id
  map_comp g h := f.map_comp h g

def isoOut {C D : SmallCat} {f g : CatFunctor C D} (i : OMA.S_mo_351434.NatIso f g) :
    F f ≅ F g :=
  CategoryTheory.NatIso.ofComponents (fun a => ⟨i.hom a, i.inv a, i.inv_hom a, i.hom_inv a⟩)
    (fun h => (i.naturality h).symm)

def isoIn {C D : SmallCat} {f g : CatFunctor C D} (i : F f ≅ F g) :
    OMA.S_mo_351434.NatIso f g where
  hom := i.hom.app
  inv := i.inv.app
  hom_inv a := i.inv_hom_id_app a
  inv_hom a := i.hom_inv_id_app a
  naturality h := (i.hom.naturality h).symm

lemma eqv {C D : SmallCat} (f : CatFunctor C D) : IsEquiv f ↔ (F f).IsEquivalence := by
  constructor
  · rintro ⟨g, ⟨i⟩, ⟨j⟩⟩
    exact Functor.IsEquivalence.mk' (F g) (isoOut i) (isoOut j)
  · intro h
    let e := (F f).asEquivalence
    exact ⟨back e.inverse, ⟨isoIn e.unitIso⟩, ⟨isoIn e.counitIso⟩⟩

def adjOut {C D : SmallCat} {l : CatFunctor D C} {r : CatFunctor C D}
    (a : OMA.S_mo_351434.Adjunction l r) : F l ⊣ F r :=
  CategoryTheory.Adjunction.mkOfHomEquiv {
    homEquiv := a.homEquiv
    homEquiv_naturality_left_symm := by
      intro x' x y f g
      apply (a.homEquiv x' y).injective
      exact ((a.homEquiv x' y).apply_symm_apply (D.comp g f)).trans
        (((a.nat_left f ((a.homEquiv x y).symm g)).trans
          (congrArg (fun k => D.comp k f) ((a.homEquiv x y).apply_symm_apply g))).symm)
    homEquiv_naturality_right := fun f g => a.nat_right g f }

def adjIn {C D : SmallCat} {l : CatFunctor D C} {r : CatFunctor C D}
    (a : F l ⊣ F r) : OMA.S_mo_351434.Adjunction l r where
  homEquiv := a.homEquiv
  nat_left g f := a.homEquiv_naturality_left g f
  nat_right h f := a.homEquiv_naturality_right f h

abbrev du {C : SmallCat} (d : ContravariantDuality C) : (O C)ᵒᵖ ⥤ O C where
  obj x := d.obj x.unop
  map f := d.map f.unop
  map_id x := d.map_id x.unop
  map_comp f g := d.map_comp f.unop g.unop

def dd {C : SmallCat} (d : ContravariantDuality C) : 𝟭 (O C) ≅ (du d).rightOp ⋙ du d :=
  CategoryTheory.NatIso.ofComponents (fun a => ⟨d.ddual_hom a, d.ddual_inv a, d.ddual_inv_hom a, d.ddual_hom_inv a⟩)
    (fun f => (d.ddual_nat f).symm)

abbrev de {C : SmallCat} (d : ContravariantDuality C) : (O C)ᵒᵖ ≌ O C :=
  CategoryTheory.Equivalence.mk (du d) (du d).rightOp (CategoryTheory.NatIso.op (dd d)).symm (dd d).symm

def tr (S : DualizableSpan) (A : S.span.CX.Obj) (B : S.span.CY.Obj) :
    S.span.CY.Hom B (S.span.qLower.obj (S.span.actLeft.obj A)) ≃
      S.span.CX.Hom (S.dualX.obj A) (S.span.pLower.obj (S.span.actRight.obj (S.dualY.obj B))) :=
  ((S.span.qAdj.homEquiv B (S.span.actLeft.obj A)).symm.trans (S.transpose A B)).trans
    (S.span.pAdj.homEquiv _ _)

lemma trX (S : DualizableSpan) {A A' : S.span.CX.Obj} {B : S.span.CY.Obj}
    (f : S.span.CX.Hom A A') (g : S.span.CY.Hom B ((phiXY S.span).obj A)) :
    tr S A' B (S.span.CY.comp ((phiXY S.span).map f) g) =
      S.span.CX.comp (tr S A B g) (S.dualX.map f) := by
  change S.span.CY.Hom B (S.span.qLower.obj (S.span.actLeft.obj A)) at g
  have h := S.span.qAdj.nat_right (S.span.actLeft.map f) ((S.span.qAdj.homEquiv B _).symm g)
  simp only [Equiv.apply_symm_apply] at h
  simp only [phiXY, phiYX, CatFunctor.comp]
  simp only [tr, Equiv.trans_apply]
  rw [← h, Equiv.symm_apply_apply,
    S.transpose_nat_X, S.span.pAdj.nat_left]

lemma trY (S : DualizableSpan) {A : S.span.CX.Obj} {B B' : S.span.CY.Obj}
    (f : S.span.CY.Hom B B') (g : S.span.CY.Hom B' ((phiXY S.span).obj A)) :
    tr S A B (S.span.CY.comp g f) =
      S.span.CX.comp ((phiYX S.span).map (S.dualY.map f)) (tr S A B' g) := by
  change S.span.CY.Hom B' (S.span.qLower.obj (S.span.actLeft.obj A)) at g
  have h := S.span.qAdj.nat_left f ((S.span.qAdj.homEquiv B' _).symm g)
  simp only [Equiv.apply_symm_apply] at h
  simp only [phiXY, phiYX, CatFunctor.comp]
  simp only [tr, Equiv.trans_apply]
  rw [← h, Equiv.symm_apply_apply, S.transpose_nat_Y, S.span.pAdj.nat_right]

def adjXY (S : DualizableSpan) : F (leftAdjXY S) ⊣ F (phiXY S.span) :=
  CategoryTheory.Adjunction.mkOfHomEquiv {
    homEquiv := fun B A => ((de S.dualX).toAdjunction.homEquiv (Opposite.op ((phiYX S.span).obj (S.dualY.obj B))) A).trans ((opEquiv _ _).trans (by exact (tr S A B).symm))
    homEquiv_naturality_left_symm := by
      intro B B' A f g
      let Q := phiYX S.span
      let a := (de S.dualX).toAdjunction
      let T : O S.span.CX := Q.obj (S.dualY.obj B)
      let T' : O S.span.CX := Q.obj (S.dualY.obj B')
      let e := a.homEquiv (Opposite.op T) A
      let e' := a.homEquiv (Opposite.op T') A
      let opH := fun h : (S.dualX.obj A : O S.span.CX) ⟶ T => h.op
      let opH' := fun h : (S.dualX.obj A : O S.span.CX) ⟶ T' => h.op
      change e.symm (opH (tr S A B (S.span.CY.comp g f))) =
        S.span.CX.comp (e'.symm (opH' (tr S A B' g))) ((leftAdjXY S).map f)
      exact (congrArg (fun h => e.symm (opH h)) (trY S f g)).trans
        (a.homEquiv_naturality_left_symm (((F Q).map (S.dualY.map f)).op) (opH' (tr S A B' g)))
    homEquiv_naturality_right := by
      intro B A A' f g
      let a := (de S.dualX).toAdjunction
      let T : O S.span.CX := (phiYX S.span).obj (S.dualY.obj B)
      let e := a.homEquiv (Opposite.op T) A
      let e' := a.homEquiv (Opposite.op T) A'
      change (tr S A' B).symm ((e' (S.span.CX.comp g f)).unop) =
        S.span.CY.comp ((phiXY S.span).map g) ((tr S A B).symm ((e f).unop))
      apply (tr S A' B).injective
      have k := a.homEquiv_naturality_right (X := Opposite.op T) f g
      have h₂ : (e' (S.span.CX.comp g f)).unop = S.span.CX.comp ((e f).unop) (S.dualX.map g) :=
        congrArg Quiver.Hom.unop k
      have h₃ := congrArg (fun k => S.span.CX.comp k (S.dualX.map g))
        ((tr S A B).apply_symm_apply ((e f).unop)).symm
      exact ((tr S A' B).apply_symm_apply ((e' (S.span.CX.comp g f)).unop)).trans
        (h₂.trans (h₃.trans ((trX S g ((tr S A B).symm ((e f).unop))).symm))) }


def adjYX (S : DualizableSpan) : F (leftAdjYX S) ⊣ F (phiYX S.span) := by
  let a := ((de S.dualX).symm.toAdjunction.comp (adjXY S).op).comp (de S.dualY).toAdjunction
  exact a.ofNatIsoRight (CategoryTheory.NatIso.ofComponents
    (fun B => ((dd S.dualX).app ((phiYX S.span).obj (S.dualY.obj (S.dualY.obj B)))).symm ≪≫
      (F (phiYX S.span)).mapIso ((dd S.dualY).app B).symm)
    (by
      intro B B' f
      let X := S.span.CX
      let Q := phiYX S.span
      let d := S.dualX
      let e := S.dualY
      change X.comp (X.comp (Q.map (e.ddual_inv B')) (d.ddual_inv (Q.obj (e.obj (e.obj B')))))
        (d.map (d.map (Q.map (e.map (e.map f))))) =
        X.comp (Q.map f) (X.comp (Q.map (e.ddual_inv B)) (d.ddual_inv (Q.obj (e.obj (e.obj B)))))
      have hx := (dd d).inv.naturality (Q.map (e.map (e.map f)))
      change X.comp (d.ddual_inv _) (d.map (d.map (Q.map (e.map (e.map f))))) =
        X.comp (Q.map (e.map (e.map f))) (d.ddual_inv _) at hx
      have hy := (dd e).inv.naturality f
      change S.span.CY.comp (e.ddual_inv B') (e.map (e.map f)) =
        S.span.CY.comp f (e.ddual_inv B) at hy
      rw [X.comp_assoc, hx, ← X.comp_assoc, ← Q.map_comp, hy, Q.map_comp, X.comp_assoc]))

instance {C : SmallCat} (d : ContravariantDuality C) : (du d).IsEquivalence :=
  (de d).isEquivalence_functor

lemma symmEq (S : DualizableSpan) : IsEquiv (phiXY S.span) ↔ IsEquiv (phiYX S.span) := by
  rw [eqv, eqv]
  constructor
  · intro h
    have : (F (leftAdjYX S)).IsEquivalence := by
      change ((du S.dualX).rightOp ⋙ (F (phiXY S.span)).op ⋙ du S.dualY).IsEquivalence
      infer_instance
    exact (adjYX S).isEquivalence_right_of_isEquivalence_left
  · intro h
    have : (F (leftAdjXY S)).IsEquivalence := by
      change ((du S.dualY).rightOp ⋙ (F (phiYX S.span)).op ⋙ du S.dualX).IsEquivalence
      infer_instance
    exact (adjXY S).isEquivalence_right_of_isEquivalence_left

end OMA.P_mo_351434

open OMA.P_mo_351434

theorem OMA.solution : type_of% @OMA.S_mo_351434.main := by
  refine ⟨fun S => ⟨⟨adjIn (adjXY S)⟩, ⟨adjIn (adjYX S)⟩, symmEq S⟩,
    fun R L₁ L₂ a b => ⟨isoIn ((adjOut a).leftAdjointUniq (adjOut b))⟩, ?_, ?_⟩
  · have h : IsEquiv (phiXY fin2SwapSpan.span) := by
      rw [eqv]
      constructor
      · constructor
        intro A B f g h
        change (phiXY fin2SwapSpan.span).map f = (phiXY fin2SwapSpan.span).map g at h
        funext i x y
        cases i
        · exact congrFun (congrFun (congrFun h true) (Sum.inl x)) (Sum.inl y)
        · exact congrFun (congrFun (congrFun h false) (Sum.inr x)) (Sum.inr y)
      · constructor
        intro A B g
        refine ⟨fun i x y => match i with
          | false => g true (Sum.inl x) (Sum.inl y)
          | true => g false (Sum.inr x) (Sum.inr y), ?_⟩
        change (phiXY fin2SwapSpan.span).map _ = g
        funext i x y
        cases i <;> cases x <;> cases y <;> first | rfl | exact Empty.elim ‹Empty›
      · constructor
        intro B
        refine ⟨fun i => B (!i), ⟨CategoryTheory.Iso.mk ?_ ?_ ?_ ?_⟩⟩
        · intro i x y
          cases i
          · exact Sum.inr y = x
          · exact Sum.inl y = x
        · intro i x y
          cases i
          · exact Sum.inr x = y
          · exact Sum.inl x = y
        · funext i x y
          cases i <;> cases x <;> cases y <;> try exact Empty.elim ‹Empty›
          all_goals
            rename_i x y
            apply propext
            constructor
            · rintro ⟨z, h, k⟩
              exact h.symm.trans k
            · intro h
              exact ⟨x, rfl, h⟩
        · funext i x y
          cases i <;> apply propext <;> constructor
          · rintro ⟨z, h, k⟩
            exact Sum.inr.inj (h.trans k.symm)
          · intro h
            exact ⟨Sum.inr x, rfl, congrArg Sum.inr h.symm⟩
          · rintro ⟨z, h, k⟩
            exact Sum.inl.inj (h.trans k.symm)
          · intro h
            exact ⟨Sum.inl x, rfl, congrArg Sum.inl h.symm⟩
    refine ⟨h, (symmEq fin2SwapSpan).mp h, ?_⟩
    intro e
    have := congrFun e false
    cases this
  · constructor
    · rw [eqv]
      exact inferInstanceAs ((𝟭 (O natLeCat)).IsEquivalence)
    · rintro ⟨g, _, ⟨i⟩⟩
      have h : 1 ≤ 0 := (i.inv (1 : Nat)).down
      exact Nat.not_succ_le_zero 0 h
