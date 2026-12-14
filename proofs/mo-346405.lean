import OMAStatements.S_mo_346405
import Mathlib

open OMA.S_mo_346405

namespace OMA.P_mo_346405
variable {C : ClosedMonoidalCat} (M : ClosedModule C)

@[local simp] theorem cat_id_comp (D : SmallCat) {a b} (f : D.Hom a b) : D.comp (D.id a) f = f := D.id_comp f
@[local simp] theorem cat_comp_id (D : SmallCat) {a b} (f : D.Hom a b) : D.comp f (D.id b) = f := D.comp_id f
@[local simp] theorem cat_assoc (D : SmallCat) {a b c d} (f : D.Hom a b) (g : D.Hom b c) (h : D.Hom c d) :
    D.comp (D.comp f g) h = D.comp f (D.comp g h) := D.comp_assoc f g h

def preIso {D : SmallCat} {a b} (i : CatIso D a b) (e : D.Obj) : D.Hom b e ≃ D.Hom a e :=
  ⟨D.comp i.hom, D.comp i.inv,
    fun f => by rw [← D.comp_assoc, i.inv_hom, D.id_comp],
    fun f => by rw [← D.comp_assoc, i.hom_inv, D.id_comp]⟩

theorem repIso {D : SmallCat} {a b : D.Obj} (E : ∀ x, D.Hom x a ≃ D.Hom x b)
    (nat : ∀ {x y} (f : D.Hom x y) (g : D.Hom y a), E x (D.comp f g) = D.comp f (E y g)) :
    Nonempty (CatIso D a b) := by
  let hom := E a (D.id a)
  let inv := (E b).symm (D.id b)
  have h₁ : D.comp inv hom = D.id b := by
    rw [← nat, D.comp_id, Equiv.apply_symm_apply]
  have h₂ : D.comp hom inv = D.id a := by
    apply (E a).injective
    rw [nat, Equiv.apply_symm_apply, D.comp_id]
  exact ⟨⟨hom, inv, h₂, h₁⟩⟩

theorem cotInv {a b : M.D.Obj} {c : C.Obj} {e : M.D.Obj} (f : M.D.Hom a b)
    (g : M.D.Hom b (M.cotensorData.cotensor c e)) :
    (M.cotensorData.adjCotensor a c e).symm (M.D.comp f g) =
      M.D.comp (M.actMap f (C.id c)) ((M.cotensorData.adjCotensor b c e).symm g) := by
  apply (M.cotensorData.adjCotensor a c e).injective
  rw [Equiv.apply_symm_apply, M.cotensorData.adjCotensor_nat_left, Equiv.apply_symm_apply]

theorem mapInv {d e : M.D.Obj} {a b : C.Obj} (f : C.Hom a b)
    (g : C.Hom b (M.enrichedHomData.mapObj d e)) :
    (M.enrichedHomData.adjMap d a e).symm (C.comp f g) =
      M.D.comp (M.actMap (M.D.id d) f) ((M.enrichedHomData.adjMap d b e).symm g) := by
  apply (M.enrichedHomData.adjMap d a e).injective
  rw [Equiv.apply_symm_apply, M.enrichedHomData.adjMap_nat_left, Equiv.apply_symm_apply]

theorem actSplit {a b : M.D.Obj} {c d : C.Obj} (f : M.D.Hom a b) (g : C.Hom c d) :
    M.D.comp (M.actMap f (C.id c)) (M.actMap (M.D.id b) g) = M.actMap f g := by
  rw [← M.act_comp, M.D.comp_id, C.id_comp]

theorem actSplit' {a b : M.D.Obj} {c d : C.Obj} (f : M.D.Hom a b) (g : C.Hom c d) :
    M.D.comp (M.actMap (M.D.id a) g) (M.actMap f (C.id d)) = M.actMap f g := by
  rw [← M.act_comp, M.D.id_comp, C.comp_id]

theorem cotEval {d e : M.D.Obj} {c : C.Obj} (g : M.D.Hom d (M.cotensorData.cotensor c e)) :
    (M.cotensorData.adjCotensor d c e).symm g =
      M.D.comp (M.actMap g (C.id c)) (M.cotensorEv c e) := by
  have h := cotInv M g (M.D.id (M.cotensorData.cotensor c e))
  rwa [M.D.comp_id] at h

theorem mapEval {d e : M.D.Obj} {c : C.Obj} (g : C.Hom c (M.enrichedHomData.mapObj d e)) :
    (M.enrichedHomData.adjMap d c e).symm g =
      M.D.comp (M.actMap (M.D.id d) g) (M.mapEv d e) := by
  have h := mapInv M g (C.id (M.enrichedHomData.mapObj d e))
  rwa [C.comp_id] at h

theorem cotR {d x y : M.D.Obj} {c : C.Obj} (g : M.D.Hom (M.actObj d c) x) (p : M.D.Hom x y) :
    M.D.comp (M.cotensorData.adjCotensor d c x g) (M.cotensorMapR c p) =
      M.cotensorData.adjCotensor d c y (M.D.comp g p) := by
  unfold ClosedModule.cotensorMapR
  rw [← M.cotensorData.adjCotensor_nat_left, ← M.D.comp_assoc, ← cotEval M, Equiv.symm_apply_apply]

theorem cotL {d x : M.D.Obj} {k l : C.Obj} (j : C.Hom k l) (g : M.D.Hom (M.actObj d l) x) :
    M.D.comp (M.cotensorData.adjCotensor d l x g) (M.cotensorMapL j x) =
      M.cotensorData.adjCotensor d k x (M.D.comp (M.actMap (M.D.id d) j) g) := by
  unfold ClosedModule.cotensorMapL
  rw [← M.cotensorData.adjCotensor_nat_left, ← M.D.comp_assoc, actSplit, ← actSplit' M, M.D.comp_assoc,
    ← cotEval M, Equiv.symm_apply_apply]

theorem mapR {d x y : M.D.Obj} {c : C.Obj} (g : M.D.Hom (M.actObj d c) x) (p : M.D.Hom x y) :
    C.comp (M.enrichedHomData.adjMap d c x g) (M.mapMapR d p) =
      M.enrichedHomData.adjMap d c y (M.D.comp g p) := by
  unfold ClosedModule.mapMapR
  rw [← M.enrichedHomData.adjMap_nat_left, ← M.D.comp_assoc, ← mapEval M, Equiv.symm_apply_apply]

theorem mapL {a b x : M.D.Obj} {c : C.Obj} (i : M.D.Hom a b) (g : M.D.Hom (M.actObj b c) x) :
    C.comp (M.enrichedHomData.adjMap b c x g) (M.mapMapL i x) =
      M.enrichedHomData.adjMap a c x (M.D.comp (M.actMap i (C.id c)) g) := by
  unfold ClosedModule.mapMapL
  rw [← M.enrichedHomData.adjMap_nat_left, ← M.D.comp_assoc, actSplit', ← actSplit M, M.D.comp_assoc,
    ← mapEval M, Equiv.symm_apply_apply]

theorem cotAssoc (c₁ c₂ : C.Obj) (e : M.D.Obj) :
    Nonempty (CatIso M.D (M.cotensorData.cotensor (C.tensorObj c₁ c₂) e)
      (M.cotensorData.cotensor c₁ (M.cotensorData.cotensor c₂ e))) := by
  apply repIso (fun d => (((M.cotensorData.adjCotensor d (C.tensorObj c₁ c₂) e).symm.trans
    (preIso (M.modAssoc d c₁ c₂) e)).trans (M.cotensorData.adjCotensor (M.actObj d c₁) c₂ e)).trans
      (M.cotensorData.adjCotensor d c₁ (M.cotensorData.cotensor c₂ e)))
  intro a b f g
  simp only [Equiv.trans_apply, preIso, Equiv.coe_fn_mk, cotInv, ← M.cotensorData.adjCotensor_nat_left]
  congr 2
  rw [← M.D.comp_assoc, ← M.D.comp_assoc, M.modAssoc_nat, C.tensor_id]

theorem cotUnit (e : M.D.Obj) :
    Nonempty (CatIso M.D (M.cotensorData.cotensor C.unit e) e) := by
  apply repIso (fun d => (M.cotensorData.adjCotensor d C.unit e).symm.trans (preIso (M.modUnit d) e).symm)
  intro a b f g
  simp only [Equiv.trans_apply, preIso, Equiv.symm_mk, Equiv.coe_fn_mk, cotInv]
  have h : M.D.comp (M.modUnit a).inv (M.actMap f (C.id C.unit)) = M.D.comp f (M.modUnit b).inv := by
    calc
      _ = M.D.comp (M.modUnit a).inv (M.D.comp (M.actMap f (C.id C.unit))
          (M.D.comp (M.modUnit b).hom (M.modUnit b).inv)) := by
        rw [(M.modUnit b).hom_inv, M.D.comp_id]
      _ = M.D.comp (M.modUnit a).inv (M.D.comp
          (M.D.comp (M.actMap f (C.id C.unit)) (M.modUnit b).hom) (M.modUnit b).inv) := by
        rw [M.D.comp_assoc (M.actMap f (C.id C.unit))]
      _ = _ := by
        rw [M.modUnit_nat, ← M.D.comp_assoc, ← M.D.comp_assoc, (M.modUnit a).inv_hom, M.D.id_comp]
  rw [← M.D.comp_assoc, h, M.D.comp_assoc]

theorem invAssoc {a b : M.D.Obj} {x y z w : C.Obj}
    (f : M.D.Hom a b) (g : C.Hom x y) (h : C.Hom z w) :
    M.D.comp (M.modAssoc a x z).inv (M.actMap (M.actMap f g) h) =
      M.D.comp (M.actMap f (C.tensorMap g h)) (M.modAssoc b y w).inv := by
  calc
    _ = M.D.comp (M.modAssoc a x z).inv (M.D.comp (M.actMap (M.actMap f g) h)
        (M.D.comp (M.modAssoc b y w).hom (M.modAssoc b y w).inv)) := by
      rw [(M.modAssoc b y w).hom_inv, M.D.comp_id]
    _ = M.D.comp (M.modAssoc a x z).inv (M.D.comp
        (M.D.comp (M.actMap (M.actMap f g) h) (M.modAssoc b y w).hom) (M.modAssoc b y w).inv) := by
      rw [M.D.comp_assoc (M.actMap (M.actMap f g) h)]
    _ = _ := by
      rw [M.modAssoc_nat, ← M.D.comp_assoc, ← M.D.comp_assoc, (M.modAssoc a x z).inv_hom, M.D.id_comp]

theorem mapTensor (d e : M.D.Obj) (c : C.Obj) :
    Nonempty (CatIso C.toSmallCat (M.enrichedHomData.mapObj (M.actObj d c) e)
      (C.homL c (M.enrichedHomData.mapObj d e))) := by
  apply repIso (fun x => (((M.enrichedHomData.adjMap (M.actObj d c) x e).symm.trans
    (preIso (M.modAssoc d c x) e).symm).trans (M.enrichedHomData.adjMap d (C.tensorObj c x) e)).trans
    (C.adjL c x (M.enrichedHomData.mapObj d e)))
  intro a b f g
  simp only [Equiv.trans_apply, preIso, Equiv.symm_mk, Equiv.coe_fn_mk, mapInv,
    ← C.adjL_nat_left, ← M.enrichedHomData.adjMap_nat_left]
  congr 2
  rw [← M.D.comp_assoc, ← M.D.comp_assoc, ← M.act_id d c, invAssoc]

theorem mapCot (d e : M.D.Obj) (c : C.Obj) :
    Nonempty (CatIso C.toSmallCat (M.enrichedHomData.mapObj d (M.cotensorData.cotensor c e))
      (C.homR c (M.enrichedHomData.mapObj d e))) := by
  apply repIso (fun x => ((((M.enrichedHomData.adjMap d x (M.cotensorData.cotensor c e)).symm.trans
    (M.cotensorData.adjCotensor (M.actObj d x) c e).symm).trans (preIso (M.modAssoc d x c) e).symm).trans
    (M.enrichedHomData.adjMap d (C.tensorObj x c) e)).trans (C.adjR x c (M.enrichedHomData.mapObj d e)))
  intro a b f g
  simp only [Equiv.trans_apply, preIso, Equiv.symm_mk, Equiv.coe_fn_mk, mapInv, cotInv,
    ← C.adjR_nat_left, ← M.enrichedHomData.adjMap_nat_left]
  congr 2
  rw [← M.D.comp_assoc, ← M.D.comp_assoc, invAssoc]

theorem leftLaw (d e : M.D.Obj) :
    C.comp (C.tensorMap (M.enrichedUnit d) (C.id (M.enrichedHomData.mapObj d e)))
        (M.enrichedComp d d e) = (C.leftUnitor (M.enrichedHomData.mapObj d e)).hom := by
  apply (M.enrichedHomData.adjMap d _ e).symm.injective
  simp only [ClosedModule.enrichedComp, mapInv, Equiv.symm_apply_apply]
  rw [← M.D.comp_assoc, ← invAssoc, M.D.comp_assoc]
  rw [← M.D.comp_assoc (M.actMap (M.actMap (M.D.id d) (M.enrichedUnit d)) _) (M.actMap (M.mapEv d d) _),
    ← M.act_comp, C.id_comp, ← mapEval M, ClosedModule.enrichedUnit, Equiv.symm_apply_apply]
  rw [← M.mod_triangle_left]
  simp only [← M.D.comp_assoc, (M.modAssoc d C.unit _).inv_hom, M.D.id_comp]
  rw [mapEval M]

theorem rightLaw (d e : M.D.Obj) :
    C.comp (C.tensorMap (C.id (M.enrichedHomData.mapObj d e)) (M.enrichedUnit e))
        (M.enrichedComp d e e) = (C.rightUnitor (M.enrichedHomData.mapObj d e)).hom := by
  apply (M.enrichedHomData.adjMap d _ e).symm.injective
  simp only [ClosedModule.enrichedComp, mapInv, Equiv.symm_apply_apply]
  rw [← M.D.comp_assoc, ← invAssoc, M.act_id, M.D.comp_assoc]
  rw [← M.D.comp_assoc (M.actMap (M.D.id (M.actObj d _)) (M.enrichedUnit e)) (M.actMap (M.mapEv d e) _),
    actSplit' M, ← actSplit M (M.mapEv d e) (M.enrichedUnit e), M.D.comp_assoc,
    ← mapEval M, ClosedModule.enrichedUnit, Equiv.symm_apply_apply, M.modUnit_nat,
    ← M.mod_triangle_right, M.D.comp_assoc, ← M.D.comp_assoc (M.modAssoc d _ C.unit).inv,
    (M.modAssoc d _ C.unit).inv_hom, M.D.id_comp]
  exact (mapEval M _).symm
end OMA.P_mo_346405

namespace OMA.P_mo_346405
variable {C : ClosedMonoidalCat} (M : ClosedModule C)
variable {a b x y : M.D.Obj} {k l : C.Obj}
variable (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y)

def probCot : M.PushoutProductProblem i j p ≃ M.PullbackCotensorProblem i j p where
  toFun q := ⟨M.cotensorData.adjCotensor a l x q.f₁, M.cotensorData.adjCotensor b k x q.f₂,
    M.cotensorData.adjCotensor b l y q.g,
    by rw [cotL M, ← M.cotensorData.adjCotensor_nat_left, q.compat],
    by rw [cotR M, ← M.cotensorData.adjCotensor_nat_left, q.comm₁],
    by rw [cotR M, cotL M, q.comm₂]⟩
  invFun q := ⟨(M.cotensorData.adjCotensor a l x).symm q.u₁,
    (M.cotensorData.adjCotensor b k x).symm q.u₂, (M.cotensorData.adjCotensor b l y).symm q.v,
    by
      apply (M.cotensorData.adjCotensor a k x).injective
      rw [← cotL M, M.cotensorData.adjCotensor_nat_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply, q.compat],
    by
      apply (M.cotensorData.adjCotensor a l y).injective
      rw [← cotR M, M.cotensorData.adjCotensor_nat_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply, q.comm₁],
    by
      apply (M.cotensorData.adjCotensor b k y).injective
      rw [← cotR M, ← cotL M, Equiv.apply_symm_apply, Equiv.apply_symm_apply, q.comm₂]⟩
  left_inv := by rintro ⟨f₁,f₂,g,h₁,h₂,h₃⟩; simp
  right_inv := by rintro ⟨u₁,u₂,v,h₁,h₂,h₃⟩; simp

def probMap : M.PushoutProductProblem i j p ≃ M.PullbackMapProblem i j p where
  toFun q := ⟨M.enrichedHomData.adjMap a l x q.f₁, M.enrichedHomData.adjMap b k x q.f₂,
    M.enrichedHomData.adjMap b l y q.g,
    by rw [← M.enrichedHomData.adjMap_nat_left, mapL M, q.compat],
    by rw [mapR M, mapL M, q.comm₁],
    by rw [mapR M, ← M.enrichedHomData.adjMap_nat_left, q.comm₂]⟩
  invFun q := ⟨(M.enrichedHomData.adjMap a l x).symm q.w₁,
    (M.enrichedHomData.adjMap b k x).symm q.w₂, (M.enrichedHomData.adjMap b l y).symm q.z,
    by
      apply (M.enrichedHomData.adjMap a k x).injective
      rw [M.enrichedHomData.adjMap_nat_left, ← mapL M, Equiv.apply_symm_apply, Equiv.apply_symm_apply, q.compat],
    by
      apply (M.enrichedHomData.adjMap a l y).injective
      rw [← mapR M, ← mapL M, Equiv.apply_symm_apply, Equiv.apply_symm_apply, q.comm₁],
    by
      apply (M.enrichedHomData.adjMap b k y).injective
      rw [← mapR M, M.enrichedHomData.adjMap_nat_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply, q.comm₂]⟩
  left_inv := by rintro ⟨f₁,f₂,g,h₁,h₂,h₃⟩; simp
  right_inv := by rintro ⟨w₁,w₂,z,h₁,h₂,h₃⟩; simp

def liftCot (q : M.PushoutProductProblem i j p) :
    M.PushoutProductLift q ≃ M.PullbackCotensorLift (probCot M i j p q) where
  toFun t := ⟨M.cotensorData.adjCotensor b l x t.lift,
    by rw [← M.cotensorData.adjCotensor_nat_left, t.left₁]; rfl,
    by rw [cotL M, t.left₂]; rfl,
    by rw [cotR M, t.right]; rfl⟩
  invFun t := ⟨(M.cotensorData.adjCotensor b l x).symm t.lift,
    by
      apply (M.cotensorData.adjCotensor a l x).injective
      rw [M.cotensorData.adjCotensor_nat_left, Equiv.apply_symm_apply, t.left₁]; rfl,
    by
      apply (M.cotensorData.adjCotensor b k x).injective
      rw [← cotL M, Equiv.apply_symm_apply, t.left₂]; rfl,
    by
      apply (M.cotensorData.adjCotensor b l y).injective
      rw [← cotR M, Equiv.apply_symm_apply, t.right]; rfl⟩
  left_inv := by rintro ⟨f,h₁,h₂,h₃⟩; simp
  right_inv := by rintro ⟨f,h₁,h₂,h₃⟩; simp

def liftMap (q : M.PushoutProductProblem i j p) :
    M.PushoutProductLift q ≃ M.PullbackMapLift (probMap M i j p q) where
  toFun t := ⟨M.enrichedHomData.adjMap b l x t.lift,
    by rw [mapL M, t.left₁]; rfl,
    by rw [← M.enrichedHomData.adjMap_nat_left, t.left₂]; rfl,
    by rw [mapR M, t.right]; rfl⟩
  invFun t := ⟨(M.enrichedHomData.adjMap b l x).symm t.lift,
    by
      apply (M.enrichedHomData.adjMap a l x).injective
      rw [← mapL M, Equiv.apply_symm_apply, t.left₁]; rfl,
    by
      apply (M.enrichedHomData.adjMap b k x).injective
      rw [M.enrichedHomData.adjMap_nat_left, Equiv.apply_symm_apply, t.left₂]; rfl,
    by
      apply (M.enrichedHomData.adjMap b l y).injective
      rw [← mapR M, Equiv.apply_symm_apply, t.right]; rfl⟩
  left_inv := by rintro ⟨f,h₁,h₂,h₃⟩; simp
  right_inv := by rintro ⟨f,h₁,h₂,h₃⟩; simp

theorem transfer (h : ∀ q : M.PushoutProductProblem i j p, Nonempty (M.PushoutProductLift q)) :
    (∀ q : M.PullbackCotensorProblem i j p, Nonempty (M.PullbackCotensorLift q)) ∧
    (∀ q : M.PullbackMapProblem i j p, Nonempty (M.PullbackMapLift q)) := by
  constructor
  · intro q
    obtain ⟨q, rfl⟩ := (probCot M i j p).surjective q
    exact (h q).map (liftCot M i j p q)
  · intro q
    obtain ⟨q, rfl⟩ := (probMap M i j p).surjective q
    exact (h q).map (liftMap M i j p q)

def boolModule : ClosedModule boolClosedMonoidal where
  D := boolCat
  actObj := boolClosedMonoidal.tensorObj
  actMap := boolClosedMonoidal.tensorMap
  act_id := boolClosedMonoidal.tensor_id
  act_comp := boolClosedMonoidal.tensor_comp
  modAssoc := boolClosedMonoidal.assoc
  modAssoc_nat := boolClosedMonoidal.assoc_nat
  modUnit := boolClosedMonoidal.rightUnitor
  modUnit_nat := boolClosedMonoidal.rightUnitor_nat
  mod_triangle_left := fun _ _ => rfl
  mod_triangle_right := fun _ _ => rfl
  cotensorData := ⟨boolClosedMonoidal.homR, boolClosedMonoidal.adjR, boolClosedMonoidal.adjR_nat_left⟩
  enrichedHomData := ⟨boolClosedMonoidal.homL, boolClosedMonoidal.adjL, boolClosedMonoidal.adjL_nat_left⟩

def boolQuillen : QuillenModule boolClosedMonoidal boolModelClasses where
  toClosedModule := boolModule
  MD := boolModelClasses
  pushout_product_cof_cof := by
    intro a b x y k l i j p hi hj hp q
    change x = y at hp
    subst y
    exact ⟨⟨q.g, rfl, rfl, rfl⟩⟩
  pushout_product_trivCof_cof := by
    intro a b x y k l i j p hi hj hp q
    change a = b at hi
    subst b
    exact ⟨⟨q.f₁, rfl, rfl, rfl⟩⟩
  pushout_product_cof_trivCof := by
    intro a b x y k l i j p hi hj hp q
    change k = l at hj
    subst l
    exact ⟨⟨q.f₂, rfl, rfl, rfl⟩⟩

def discreteCot : HasCotensor discreteBoolModule where
  cotensor := fun _ e => e
  adjCotensor := fun _ _ _ => Equiv.refl _
  adjCotensor_nat_left := fun _ _ => rfl

theorem noDiscreteMap : IsEmpty (HasEnrichedHom discreteBoolModule) := by
  constructor
  intro H
  have h := ((H.adjMap true false false).symm (⟨Or.inl rfl⟩ : BoolLe false _)).down
  exact Bool.noConfusion h

def natMap : HasEnrichedHom natOrderModule where
  mapObj := fun (d e : Nat) => decide (d ≤ e)
  adjMap := fun (d : Nat) (c : Bool) (e : Nat) =>
    { toFun := fun f => ⟨by
        change c = false ∨ decide (d ≤ e) = true
        cases c with
        | false => exact Or.inl rfl
        | true =>
          have hf : d ≤ e := f.down
          exact Or.inr (decide_eq_true hf)⟩
      invFun := fun f => ⟨by
        cases c with
        | false => exact Nat.zero_le e
        | true =>
          have hf : true = false ∨ decide (d ≤ e) = true := f.down
          change d ≤ e
          exact of_decide_eq_true (hf.resolve_left (by decide))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  adjMap_nat_left := fun _ _ => rfl

theorem noNatCot : IsEmpty (HasCotensor natOrderModule) := by
  constructor
  intro H
  let n : Nat := H.cotensor false (0 : Nat)
  have h := (H.adjCotensor (n + 1 : Nat) false (0 : Nat) ⟨Nat.zero_le _⟩).down
  exact Nat.not_succ_le_self n h

end OMA.P_mo_346405

open OMA.P_mo_346405

theorem OMA.solution : type_of% @OMA.S_mo_346405.main := by
  refine ⟨fun C M => cotAssoc M, fun C M => cotUnit M, fun C M => mapTensor M, fun C M => mapCot M,
    ?_, fun C M => leftLaw M, fun C M => rightLaw M, ?_, ?_, ?_, ⟨⟨discreteCot⟩, noDiscreteMap⟩, ⟨⟨natMap⟩, noNatCot⟩⟩
  · intro C M d e
    exact ⟨(M.enrichedHomData.adjMap d C.unit e).symm.trans (preIso (M.modUnit d) e).symm⟩
  · intro C M a b x y k l i j p
    exact ⟨probCot M i j p, probMap M i j p, fun q => ⟨liftCot M i j p q⟩, fun q => ⟨liftMap M i j p q⟩⟩
  · intro C MC Q
    refine ⟨?_, ?_, ?_⟩
    · intro a b x y k l i j p hi hj hp
      exact transfer _ i j p (Q.pushout_product_cof_cof i j p hi hj hp)
    · intro a b x y k l i j p hi hj hp
      exact transfer _ i j p (Q.pushout_product_trivCof_cof i j p hi hj hp)
    · intro a b x y k l i j p hi hj hp
      exact transfer _ i j p (Q.pushout_product_cof_trivCof i j p hi hj hp)
  · exact ⟨boolQuillen, false, true, by change false ≠ true; decide, by change false ≠ true; decide, by change false ≠ true; decide⟩
