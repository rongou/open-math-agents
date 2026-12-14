import OMAStatements.S_mo_109147
import Mathlib

open OMA.S_mo_109147

namespace OMA.P_mo_109147

lemma fs_ext {m k : Nat} {f g : FinStarHom m k} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma hom_ext {n : Nat} {X Y : NFoldSimp n} {f g : NFoldHom X Y}
    (h : ∀ α x, f.app α x = g.app α x) : f = g := by
  cases f
  cases g
  congr
  exact funext (fun α => funext (h α))

abbrev ap {n m k : Nat} (M : SymMonNFold n) (α : Fin n → Nat) (f : FinStarHom m k) :=
  (M.map f).app α

@[simp] lemma ap_comp {n l m k : Nat} (M : SymMonNFold n) (α : Fin n → Nat)
    (g : FinStarHom m k) (f : FinStarHom l m) (x : (M.obj l).obj α) :
    ap M α (FinStarHom.comp g f) x = ap M α g (ap M α f x) := by
  simp [ap, M.map_comp, NFoldHom.comp]

@[simp] lemma ap_id {n m : Nat} (M : SymMonNFold n) (α : Fin n → Nat) (x : (M.obj m).obj α) :
    ap M α (FinStarHom.id m) x = x := by simp [ap, M.map_id, NFoldHom.id]

def segIso {n : Nat} (M : SymMonNFold n) (m : Nat) : NFoldIso (M.obj m) (nFoldPow m (M.obj 1)) where
  toHom := inertTuple M m
  invHom := M.segInv m
  left_inv := hom_ext (by intro α x; exact M.seg_left_inv m α x)
  right_inv := hom_ext (by intro α x; funext i; exact M.seg_right_inv m α x i)

lemma tuple2 {T : Type} (v : Fin 2 → T) : pairFin2 (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

lemma tensor_factor {n m : Nat} (M : SymMonNFold n) (α : Fin n → Nat)
    (f : FinStarHom m 2) (x : (M.obj m).obj α) :
    (extractTensor M).app α (pairFin2
      (ap M α (FinStarHom.comp (inertRho 2 0) f) x)
      (ap M α (FinStarHom.comp (inertRho 2 1) f) x)) =
    ap M α (FinStarHom.comp activeMul f) x := by
  simp only [ap_comp]
  let v : Fin 2 → (M.obj 1).obj α := fun i => ap M α (inertRho 2 i) (ap M α f x)
  calc
    _ = ap M α activeMul ((M.segInv 2).app α v) :=
      congrArg (fun q : Fin 2 → (M.obj 1).obj α => ap M α activeMul ((M.segInv 2).app α q)) (tuple2 v)
    _ = _ := congrArg (ap M α activeMul) (M.seg_left_inv 2 α (ap M α f x))

def cutL : FinStarHom 3 2 where
  toFun
    | none => none
    | some ⟨0, _⟩ => some 0
    | some ⟨1, _⟩ => some 1
    | some ⟨2, _⟩ => none
  map_none := rfl

def cutR : FinStarHom 3 2 where
  toFun
    | none => none
    | some ⟨0, _⟩ => none
    | some ⟨1, _⟩ => some 0
    | some ⟨2, _⟩ => some 1
  map_none := rfl

lemma cL0 : FinStarHom.comp (inertRho 2 0) cutL = inertRho 3 0 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma cL1 : FinStarHom.comp (inertRho 2 1) cutL = inertRho 3 1 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma cR0 : FinStarHom.comp (inertRho 2 0) cutR = inertRho 3 1 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma cR1 : FinStarHom.comp (inertRho 2 1) cutR = inertRho 3 2 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma mL0 : FinStarHom.comp (inertRho 2 0) mulLeft3 = FinStarHom.comp activeMul cutL := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma mL1 : FinStarHom.comp (inertRho 2 1) mulLeft3 = inertRho 3 2 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma mR0 : FinStarHom.comp (inertRho 2 0) mulRight3 = inertRho 3 0 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma mR1 : FinStarHom.comp (inertRho 2 1) mulRight3 = FinStarHom.comp activeMul cutR := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma assocMap : FinStarHom.comp activeMul mulLeft3 = FinStarHom.comp activeMul mulRight3 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma symMap : FinStarHom.comp activeMul swapMap = activeMul := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma uL : FinStarHom.comp activeMul unitLeftMap = FinStarHom.id 1 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma uR : FinStarHom.comp activeMul unitRightMap = FinStarHom.id 1 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma swap0 : FinStarHom.comp (inertRho 2 0) swapMap = inertRho 2 1 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma swap1 : FinStarHom.comp (inertRho 2 1) swapMap = inertRho 2 0 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma left0 : FinStarHom.comp (inertRho 2 0) unitLeftMap = FinStarHom.comp unitMap (zeroMap 1 0) := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma left1 : FinStarHom.comp (inertRho 2 1) unitLeftMap = FinStarHom.id 1 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma right0 : FinStarHom.comp (inertRho 2 0) unitRightMap = FinStarHom.id 1 := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl
lemma right1 : FinStarHom.comp (inertRho 2 1) unitRightMap = FinStarHom.comp unitMap (zeroMap 1 0) := by
  apply fs_ext; intro i; cases i with | none => rfl | some i => fin_cases i <;> rfl

lemma unit_factor {n : Nat} (M : SymMonNFold n) (α : Fin n → Nat) (x : (M.obj 1).obj α) :
    ap M α (FinStarHom.comp unitMap (zeroMap 1 0)) x = (extractUnit M).app α emptyFin0 := by
  rw [ap_comp]
  change ap M α unitMap (ap M α (zeroMap 1 0) x) = ap M α unitMap ((M.segInv 0).app α emptyFin0)
  congr 1
  rw [← M.seg_left_inv 0 α (ap M α (zeroMap 1 0) x)]
  congr 1
  funext i
  exact Fin.elim0 i

lemma laws {n : Nat} (M : SymMonNFold n) (α : Fin n → Nat) :
    let t := (extractTensor M).app α
    let u := (extractUnit M).app α emptyFin0
    (∀ x y z, t (pairFin2 (t (pairFin2 x y)) z) = t (pairFin2 x (t (pairFin2 y z)))) ∧
    (∀ x, t (pairFin2 u x) = x) ∧ (∀ x, t (pairFin2 x u) = x) ∧
    (∀ x y, t (pairFin2 x y) = t (pairFin2 y x)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    let xs : Fin 3 → (M.obj 1).obj α := ![x,y,z]
    let a := (M.segInv 3).app α xs
    have h (i : Fin 3) : ap M α (inertRho 3 i) a = xs i := M.seg_right_inv 3 α xs i
    have hl := tensor_factor M α cutL a
    have hr := tensor_factor M α cutR a
    rw [cL0, cL1, h, h] at hl
    rw [cR0, cR1, h, h] at hr
    have l := tensor_factor M α mulLeft3 a
    have r := tensor_factor M α mulRight3 a
    rw [mL0, mL1, ← hl, h, assocMap] at l
    rw [mR0, mR1, ← hr, h] at r
    exact l.trans r.symm
  · intro x
    simpa only [left0, left1, unit_factor, uL, ap_id] using tensor_factor M α unitLeftMap x
  · intro x
    simpa only [right0, right1, unit_factor, uR, ap_id] using tensor_factor M α unitRightMap x
  · intro x y
    let a := (M.segInv 2).app α (pairFin2 x y)
    have h (i : Fin 2) : ap M α (inertRho 2 i) a = pairFin2 x y i :=
      M.seg_right_inv 2 α _ i
    have he := tensor_factor M α swapMap a
    rw [swap0, swap1, h, h, symMap] at he
    exact he.symm

def fibVal {n m k : Nat} {M : SymMonNFold n} {α : Fin n → Nat}
    (p : (fiberOver M m k).obj α) : (M.obj m).obj α := by
  rcases p with ⟨⟨b,v⟩,h⟩
  cases h
  exact v

def fibHom {n : Nat} (M : SymMonNFold n) (m k : Nat) : NFoldHom (fiberOver M m k) (M.obj m) where
  app := fun _ p => fibVal p
  comm_d := by intros r α j i p; rcases p with ⟨⟨b,v⟩,h⟩; cases h; rfl
  comm_s := by intros r α j i p; rcases p with ⟨⟨b,v⟩,h⟩; cases h; rfl

def fibInv {n : Nat} (M : SymMonNFold n) (m k : Nat) : NFoldHom (M.obj m) (fiberOver M m k) where
  app := fun _ x => ⟨⟨constSimplex m k, x⟩, rfl⟩
  comm_d := by intros; rfl
  comm_s := by intros; rfl

def fibIso {n : Nat} (M : SymMonNFold n) (m k : Nat) : NFoldIso (fiberOver M m k) (M.obj m) where
  toHom := fibHom M m k
  invHom := fibInv M m k
  left_inv := hom_ext (by intro α p; rcases p with ⟨⟨b,v⟩,h⟩; cases h; rfl)
  right_inv := hom_ext (by intros; rfl)

def isoComp {n : Nat} {X Y Z : NFoldSimp n} (a : NFoldIso X Y) (b : NFoldIso Y Z) : NFoldIso X Z where
  toHom := NFoldHom.comp b.toHom a.toHom
  invHom := NFoldHom.comp a.invHom b.invHom
  left_inv := hom_ext (by
    intro α x
    have h := congrArg (fun f : NFoldHom Y Y => f.app α (a.toHom.app α x)) b.left_inv
    have h' := congrArg (fun f : NFoldHom X X => f.app α x) a.left_inv
    change a.invHom.app α (b.invHom.app α (b.toHom.app α (a.toHom.app α x))) = x
    simp only [NFoldHom.comp, NFoldHom.id] at h h'
    rw [h, h'])
  right_inv := hom_ext (by
    intro α x
    have h := congrArg (fun f : NFoldHom Y Y => f.app α (b.invHom.app α x)) a.right_inv
    have h' := congrArg (fun f : NFoldHom Z Z => f.app α x) b.right_inv
    change b.toHom.app α (a.toHom.app α (a.invHom.app α (b.invHom.app α x))) = x
    simp only [NFoldHom.comp, NFoldHom.id] at h h'
    rw [h, h'])

def powHom {n : Nat} {X Y : NFoldSimp n} (m : Nat) (f : NFoldHom X Y) :
    NFoldHom (nFoldPow m X) (nFoldPow m Y) where
  app := fun α x i => f.app α (x i)
  comm_d := by intros; funext i; apply f.comm_d
  comm_s := by intros; funext i; apply f.comm_s

def powIso {n : Nat} {X Y : NFoldSimp n} (m : Nat) (a : NFoldIso X Y) :
    NFoldIso (nFoldPow m X) (nFoldPow m Y) where
  toHom := powHom m a.toHom
  invHom := powHom m a.invHom
  left_inv := hom_ext (by intro α x; funext i; exact congrArg (fun f => f.app α (x i)) a.left_inv)
  right_inv := hom_ext (by intro α x; funext i; exact congrArg (fun f => f.app α (x i)) a.right_inv)

lemma liftExists {n m k : Nat} (M : SymMonNFold n) (f : FinStarHom m k)
    (α : Fin n → Nat) (x : (M.obj m).obj α) : ∃ e, IsCoCartesianLift M f x e := by
  refine ⟨⟨edgeSimplex f, x⟩, rfl, HEq.rfl, ?_⟩
  intro l g e' hb hv
  rcases e' with ⟨b,v⟩
  change b = _ at hb
  subst b
  have hv' : v = x := eq_of_heq hv
  subst v
  refine ⟨⟨edgeSimplex g, ap M α f x⟩, ⟨rfl, HEq.rfl, ?_⟩, ?_⟩
  · apply heq_of_eq
    change ap M α g (ap M α f x) = ap M α (FinStarHom.comp g f) x
    exact (ap_comp M α g f x).symm
  · rintro ⟨b,v⟩ ⟨hb,hv,_⟩
    change b = _ at hb
    subst b
    have h : v = ap M α f x := eq_of_heq hv
    subst v
    rfl

def constantFold (n : Nat) (T : Type) : NFoldSimp n where
  obj := fun _ => T
  d := fun _ _ _ _ x => x
  s := fun _ _ _ _ x => x

def constSlice (T : Type) : SimpSet where
  obj := fun _ => T
  d := fun _ _ x => x
  s := fun _ _ x => x

lemma edgeConst (T : Type) (k j : Nat) (h : j < k) (x : T) : edgeAt (constSlice T) k j h x = x := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hj : j = 0 := by omega
      subst j
      rfl
    | succ k =>
      cases j with
      | zero => exact ih 0 (by omega)
      | succ j => exact ih j (by omega)

lemma constantSegal (n : Nat) (T : Type) : IsNFoldSegal (constantFold n T) := by
  intro r α
  change IsSegal (constSlice T)
  intro k hk
  refine ⟨fun sp => sp.edges ⟨0, by omega⟩, ?_, ?_⟩
  · intro sp j
    have h (i : Nat) (hi : i < k) : sp.edges ⟨0, by omega⟩ = sp.edges ⟨i,hi⟩ := by
      induction i with
      | zero => rfl
      | succ i ih => exact (ih (by omega)).trans (sp.match_vert i hi)
    exact (edgeConst T k j.val j.isLt (sp.edges ⟨0, by omega⟩)).trans (h j.val j.isLt)
  · intro x y h
    exact (edgeConst T k 0 (by omega) x).symm.trans ((h ⟨0, by omega⟩).trans (edgeConst T k 0 (by omega) y))

def pushTuple {T : Type} [CommMonoid T] {m k : Nat} (f : FinStarHom m k) (x : Fin m → T) (j : Fin k) : T :=
  ∏ i ∈ Finset.univ.filter (fun i => f.toFun (some i) = some j), x i

lemma push_id {T : Type} [CommMonoid T] (m : Nat) (x : Fin m → T) : pushTuple (FinStarHom.id m) x = x := by
  funext j
  have h : Finset.univ.filter (fun i : Fin m => (FinStarHom.id m).toFun (some i) = some j) = {j} := by
    ext i
    simp [FinStarHom.id]
  simp [pushTuple, h]

lemma push_comp {T : Type} [CommMonoid T] {l m k : Nat} (g : FinStarHom m k) (f : FinStarHom l m)
    (x : Fin l → T) : pushTuple (FinStarHom.comp g f) x = pushTuple g (pushTuple f x) := by
  funext j
  let e : Fin m ↪ Option (Fin m) := ⟨some, fun _ _ h => Option.some.inj h⟩
  let s := Finset.univ.filter (fun i : Fin m => g.toFun (some i) = some j)
  have h := Finset.prod_fiberwise_eq_prod_filter (Finset.univ : Finset (Fin l)) (s.map e) (fun i => f.toFun (some i)) x
  rw [Finset.prod_map] at h
  symm
  change (∏ a ∈ s, ∏ i ∈ Finset.univ.filter (fun i => f.toFun (some i) = e a), x i) =
    ∏ i ∈ Finset.univ.filter (fun i : Fin l => g.toFun (f.toFun (some i)) = some j), x i
  rw [h]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  cases hf : f.toFun (some i) with
  | none => simp [e, g.map_none]
  | some a =>
    constructor
    · rintro ⟨b,hb,he⟩
      have hba : b = a := Option.some.inj he
      subst b
      exact (Finset.mem_filter.mp hb).2
    · intro ha
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

lemma push_rho {T : Type} [CommMonoid T] (m : Nat) (i : Fin m) (x : Fin m → T) (j : Fin 1) :
    pushTuple (inertRho m i) x j = x i := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  have h : Finset.univ.filter (fun a : Fin m => (inertRho m i).toFun (some a) = some 0) = {i} := by
    ext a
    simp [inertRho, Fin.ext_iff]
  simp [pushTuple, h]

def realization (n : Nat) (T : Type) [CommMonoid T] : SymMonNFold n where
  obj := fun m => constantFold n (Fin m → T)
  map := fun f => { app := fun _ x => pushTuple f x, comm_d := by intros; rfl, comm_s := by intros; rfl }
  map_id := by intro m; apply hom_ext; intro α x; exact push_id m x
  map_comp := by intro l m k g f; apply hom_ext; intro α x; exact push_comp g f x
  isSegal := fun m => constantSegal n _
  segInv := fun m => { app := fun _ xs i => xs i 0, comm_d := by intros; rfl, comm_s := by intros; rfl }
  seg_left_inv := by intro m α x; funext i; exact push_rho m i x 0
  seg_right_inv := by
    intro m α xs i
    funext j
    change pushTuple (inertRho m i) (fun i => xs i 0) j = xs i j
    rw [push_rho]
    congr
    exact Subsingleton.elim _ _

lemma realize (n : Nat) (A : CommMonoidData) :
    ∃ (M : SymMonNFold n) (φ : TypeIso ((M.obj 1).obj (fun _ => 0)) A.carrier),
      (∀ m, IsNFoldComplete (M.obj m)) ∧
      (∀ x y, φ.toFun ((extractTensor M).app (fun _ => 0) (pairFin2 x y)) = A.mul (φ.toFun x) (φ.toFun y)) ∧
      (φ.toFun ((extractUnit M).app (fun _ => 0) emptyFin0) = A.one) := by
  letI : CommMonoid A.carrier :=
    { mul := A.mul, one := A.one, mul_assoc := A.mul_assoc, one_mul := A.one_mul,
      mul_one := A.mul_one, mul_comm := A.mul_comm }
  refine ⟨realization n A.carrier, ⟨fun x => x 0, fun a _ => a, ?_, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro x; funext i; congr; exact Subsingleton.elim _ _
  · intro m r α f _; exact ⟨f,rfl⟩
  · intro x y
    change pushTuple activeMul (fun i => pairFin2 x y i 0) 0 = A.mul (x 0) (y 0)
    simp [pushTuple, activeMul, Fin.prod_univ_two, pairFin2]
    rfl
  · change pushTuple unitMap (fun i => emptyFin0 (α := Fin 1 → A.carrier) i 0) 0 = A.one
    simp [pushTuple, unitMap]
    rfl

lemma step_heq {k : Nat} {a b : NerveFinStar k} (h : a = b) (i : Fin k) : HEq (a.step i) (b.step i) := by
  subst b
  rfl

end OMA.P_mo_109147

open OMA.P_mo_109147

theorem OMA.solution : type_of% @OMA.S_mo_109147.main := by
  refine ⟨⟨symMap, assocMap, uL, uR, ?_⟩, ?_, ?_, realize⟩
  · intro h
    have h' := step_heq h 0
    have h'' : FinStarHom.id 1 = zeroMap 1 1 := eq_of_heq h'
    have hc := congrArg (fun f : FinStarHom 1 1 => f.toFun (some 0)) h''
    change some (0 : Fin 1) = none at hc
    contradiction
  · intro n M
    exact ⟨fun m => ⟨segIso M m, rfl⟩, laws M⟩
  · intro n M
    refine ⟨fun m k f α x => liftExists M f α x, fun m k => ⟨fibIso M m k⟩, ?_⟩
    intro m k
    exact ⟨isoComp (isoComp (fibIso M m k) (segIso M m))
      (powIso m ⟨(fibIso M 1 k).invHom, (fibIso M 1 k).toHom, (fibIso M 1 k).right_inv, (fibIso M 1 k).left_inv⟩)⟩
