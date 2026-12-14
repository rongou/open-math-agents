import OMAStatements.S_mo_321154

namespace OMA.S_mo_321154.Proof

open OMA.S_mo_321154

-- ============================================================================
-- Section 1: General Additive, Triangulated & Filtered Category Theory
--            (Proves Parts (1), (4), and (5) in full generality)
-- ============================================================================

lemma addCat_add_zero (C : AdditiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f C.zero = f := by
  rw [C.add_comm, C.zero_add]

lemma addCat_add_right_neg (C : AdditiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

lemma addCat_add_left_cancel (C : AdditiveCat) {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f g = C.add f h) : g = h := by
  have h1 := congrArg (C.add (C.neg f)) heq
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

lemma addCat_neg_eq_of_add_zero (C : AdditiveCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero) : g = C.neg f := by
  apply addCat_add_left_cancel C (f := f)
  rw [h, addCat_add_right_neg]

lemma addCat_neg_neg (C : AdditiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.neg (C.neg f) = f :=
  (addCat_neg_eq_of_add_zero C (C.add_left_neg f)).symm

lemma addCat_neg_zero (C : AdditiveCat) {X Y : C.Obj} :
    C.neg (C.zero : C.Hom X Y) = C.zero :=
  (addCat_neg_eq_of_add_zero C (C.zero_add C.zero)).symm

lemma addCat_neg_add (C : AdditiveCat) {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  symm
  apply addCat_neg_eq_of_add_zero C
  rw [C.add_assoc, ← C.add_assoc g, C.add_comm g (C.neg f), C.add_assoc (C.neg f),
      addCat_add_right_neg, addCat_add_zero, addCat_add_right_neg]

lemma addCat_comp_neg (C : AdditiveCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply addCat_neg_eq_of_add_zero C
  rw [← C.comp_add, addCat_add_right_neg, C.comp_zero]

lemma addCat_neg_comp (C : AdditiveCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply addCat_neg_eq_of_add_zero C
  rw [← C.add_comp, addCat_add_right_neg, C.zero_comp]

lemma addCat_eq_of_sub_zero (C : AdditiveCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f (C.neg g) = C.zero) : f = g := by
  have h1 := congrArg (fun x => C.add x g) h
  rw [C.add_assoc, C.add_left_neg, addCat_add_zero, C.zero_add] at h1
  exact h1

lemma addFunctor_map_neg {C D : AdditiveCat} (F : AdditiveFunctor C D)
    {X Y : C.Obj} (f : C.Hom X Y) :
    F.map (C.neg f) = D.neg (F.map f) := by
  apply addCat_neg_eq_of_add_zero D
  rw [← F.map_add, addCat_add_right_neg, F.map_zero]

def catIso_refl (C : AdditiveCat) (X : C.Obj) : CatIso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

def catIso_symm {C : AdditiveCat} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

def catIso_trans {C : AdditiveCat} {X Y Z : C.Obj}
    (e₁ : CatIso C X Y) (e₂ : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by rw [C.comp_assoc, ← C.comp_assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]
  inv_hom := by rw [C.comp_assoc, ← C.comp_assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]

def catIso_map {C D : AdditiveCat} (F : AdditiveFunctor C D) {X Y : C.Obj}
    (e : CatIso C X Y) : CatIso D (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

def natIso_app {C D : AdditiveCat} {F G : AdditiveFunctor C D}
    (η : NatIso F G) (X : C.Obj) : CatIso D (F.obj X) (G.obj X) where
  hom := η.toTrans.app X
  inv := η.invTrans.app X
  hom_inv := η.hom_inv X
  inv_hom := η.inv_hom X

lemma autoEquiv_F_faithful {C : AdditiveCat} (E : AddAutoEquiv C)
    {X Y : C.Obj} {f g : C.Hom X Y} (h : E.F.map f = E.F.map g) : f = g := by
  have h1 := E.unit.toTrans.naturality f
  have h2 := E.unit.toTrans.naturality g
  dsimp only [AdditiveFunctor.comp, AdditiveFunctor.id] at h1 h2
  rw [h] at h1
  have h3 : C.comp (E.unit.toTrans.app Y) f = C.comp (E.unit.toTrans.app Y) g :=
    h1.symm.trans h2
  have h4 := congrArg (C.comp (E.unit.invTrans.app Y)) h3
  erw [← C.comp_assoc, ← C.comp_assoc, E.unit.inv_hom, C.id_comp, C.id_comp] at h4
  exact h4

lemma autoEquiv_inv_faithful {C : AdditiveCat} (E : AddAutoEquiv C)
    {X Y : C.Obj} {f g : C.Hom X Y} (h : E.inv.map f = E.inv.map g) : f = g := by
  have h1 := E.counit.toTrans.naturality f
  have h2 := E.counit.toTrans.naturality g
  dsimp only [AdditiveFunctor.comp, AdditiveFunctor.id] at h1 h2
  have h3 : C.comp f (E.counit.toTrans.app X) = C.comp g (E.counit.toTrans.app X) := by
    erw [h1, h2, h]
  have h4 := congrArg (fun k => C.comp k (E.counit.invTrans.app X)) h3
  erw [C.comp_assoc, C.comp_assoc, E.counit.hom_inv, C.comp_id, C.comp_id] at h4
  exact h4

lemma autoEquiv_F_full {C : AdditiveCat} (E : AddAutoEquiv C)
    {X Y : C.Obj} (g : C.Hom (E.F.obj X) (E.F.obj Y)) :
    ∃ f : C.Hom X Y, E.F.map f = g := by
  refine ⟨C.comp (E.unit.invTrans.app Y) (C.comp (E.inv.map g) (E.unit.toTrans.app X)), ?_⟩
  apply autoEquiv_inv_faithful E
  have hnat := E.unit.toTrans.naturality
    (C.comp (E.unit.invTrans.app Y) (C.comp (E.inv.map g) (E.unit.toTrans.app X)))
  dsimp only [AdditiveFunctor.comp, AdditiveFunctor.id] at hnat
  have h1 := congrArg (fun k => C.comp k (E.unit.invTrans.app X)) hnat
  erw [C.comp_assoc, E.unit.hom_inv, C.comp_id, ← C.comp_assoc (E.unit.toTrans.app Y),
      E.unit.hom_inv, C.id_comp, C.comp_assoc, E.unit.hom_inv, C.comp_id] at h1
  exact h1

lemma autoEquiv_iterNat_faithful {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (n : Nat) {X Y : C.Obj} {f g : C.Hom X Y},
      (E.iterNat n).map f = (E.iterNat n).map g → f = g
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => autoEquiv_iterNat_faithful E n (autoEquiv_F_faithful E h)

lemma autoEquiv_iterInvNat_faithful {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (n : Nat) {X Y : C.Obj} {f g : C.Hom X Y},
      (E.iterInvNat n).map f = (E.iterInvNat n).map g → f = g
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => autoEquiv_iterInvNat_faithful E n (autoEquiv_inv_faithful E h)

lemma autoEquiv_iterInt_faithful {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (n : Int) {X Y : C.Obj} {f g : C.Hom X Y},
      (E.iterInt n).map f = (E.iterInt n).map g → f = g
  | Int.ofNat n, _, _, _, _, h => autoEquiv_iterNat_faithful E n h
  | Int.negSucc n, _, _, _, _, h => autoEquiv_iterInvNat_faithful E (n + 1) h

-- Iso lemmas for iterating an autoequivalence by integers

def autoEquiv_iterNat_add_iso {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (m n : Nat) (X : C.Obj),
      CatIso C ((E.iterNat m).obj ((E.iterNat n).obj X)) ((E.iterNat (m + n)).obj X)
  | 0, n, X => by
    rw [Nat.zero_add]
    exact catIso_refl C _
  | m + 1, n, X => by
    have h : m + 1 + n = (m + n) + 1 := Nat.succ_add m n
    rw [h]
    exact catIso_map E.F (autoEquiv_iterNat_add_iso E m n X)

def autoEquiv_iterInvNat_add_iso {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (m n : Nat) (X : C.Obj),
      CatIso C ((E.iterInvNat m).obj ((E.iterInvNat n).obj X)) ((E.iterInvNat (m + n)).obj X)
  | 0, n, X => by
    rw [Nat.zero_add]
    exact catIso_refl C _
  | m + 1, n, X => by
    have h : m + 1 + n = (m + n) + 1 := Nat.succ_add m n
    rw [h]
    exact catIso_map E.inv (autoEquiv_iterInvNat_add_iso E m n X)

def autoEquiv_F_iterInt_iso {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (n : Int) (X : C.Obj),
      CatIso C (E.F.obj ((E.iterInt n).obj X)) ((E.iterInt (n + 1)).obj X)
  | Int.ofNat _, _ => catIso_refl C _
  | Int.negSucc 0, X => natIso_app E.counit X
  | Int.negSucc (n + 1), X => natIso_app E.counit ((E.iterInvNat (n + 1)).obj X)

def autoEquiv_inv_iterInt_iso {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (n : Int) (X : C.Obj),
      CatIso C (E.inv.obj ((E.iterInt n).obj X)) ((E.iterInt (n - 1)).obj X)
  | Int.ofNat 0, X => catIso_refl C _
  | Int.ofNat (n + 1), X => by
    have h : Int.ofNat (n + 1) - 1 = Int.ofNat n := Int.add_sub_cancel (Int.ofNat n) 1
    rw [h]
    exact catIso_symm (natIso_app E.unit ((E.iterNat n).obj X))
  | Int.negSucc n, X => catIso_refl C _

def autoEquiv_iterNat_iterInt_iso {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (m : Nat) (n : Int) (X : C.Obj),
      CatIso C ((E.iterNat m).obj ((E.iterInt n).obj X)) ((E.iterInt (n + Int.ofNat m)).obj X)
  | 0, n, X => by
    change CatIso C ((E.iterInt n).obj X) ((E.iterInt (n + 0)).obj X)
    rw [Int.add_zero]
    exact catIso_refl C _
  | m + 1, n, X => by
    have h : n + Int.ofNat (m + 1) = (n + Int.ofNat m) + 1 := by
      change n + (Int.ofNat m + 1) = (n + Int.ofNat m) + 1
      rw [Int.add_assoc]
    rw [h]
    exact catIso_trans (catIso_map E.F (autoEquiv_iterNat_iterInt_iso E m n X))
      (autoEquiv_F_iterInt_iso E (n + Int.ofNat m) X)

def autoEquiv_iterInvNat_iterInt_iso {C : AdditiveCat} (E : AddAutoEquiv C) :
    ∀ (m : Nat) (n : Int) (X : C.Obj),
      CatIso C ((E.iterInvNat m).obj ((E.iterInt n).obj X)) ((E.iterInt (n - Int.ofNat m)).obj X)
  | 0, n, X => by
    change CatIso C ((E.iterInt n).obj X) ((E.iterInt (n - 0)).obj X)
    rw [Int.sub_zero]
    exact catIso_refl C _
  | m + 1, n, X => by
    have h : n - Int.ofNat (m + 1) = (n - Int.ofNat m) - 1 := by
      change n - (Int.ofNat m + 1) = (n - Int.ofNat m) - 1
      exact (Int.sub_sub n (Int.ofNat m) 1).symm
    rw [h]
    exact catIso_trans (catIso_map E.inv (autoEquiv_iterInvNat_iterInt_iso E m n X))
      (autoEquiv_inv_iterInt_iso E (n - Int.ofNat m) X)

def autoEquiv_iterInt_add_iso {C : AdditiveCat} (E : AddAutoEquiv C) (m n : Int) (X : C.Obj) :
    CatIso C ((E.iterInt m).obj ((E.iterInt n).obj X)) ((E.iterInt (m + n)).obj X) :=
  match m with
  | Int.ofNat k => by
    have h : Int.ofNat k + n = n + Int.ofNat k := Int.add_comm _ _
    rw [h]
    exact autoEquiv_iterNat_iterInt_iso E k n X
  | Int.negSucc k => by
    have h : Int.negSucc k + n = n - Int.ofNat (k + 1) := by
      rw [Int.add_comm]
      rfl
    rw [h]
    exact autoEquiv_iterInvNat_iterInt_iso E (k + 1) n X

-- ============================================================================
-- Part (1): Bounded t-Structure Obstruction
-- ============================================================================

lemma geZero_iterInvNat {T : TriangulatedCat} (t : BoundedTStructure T) :
    ∀ (k : Nat) (X : T.Obj), t.geZero X → t.geZero ((T.shift.iterInvNat k).obj X)
  | 0, _, h => h
  | k + 1, X, h => t.geZero_shift_inv _ (geZero_iterInvNat t k X h)

lemma part1_bounded_t_obstruction :
    ∀ (T : TriangulatedCat), BoundedTStructure T →
      ∀ X : T.Obj, ∃ N : Int, ∀ n : Int, n < N →
        ∀ f : T.Hom X ((T.shift.iterInt n).obj X), f = T.zero := by
  intro T t X
  obtain ⟨a, b, ha, hb⟩ := t.bounded X
  refine ⟨a - b, fun n hn f => ?_⟩
  -- Since n < a - b, we have a - (b + n) >= 1, so write a - (b + n) = Int.ofNat (k + 1)
  have hpos : (0 : Int) < a - (b + n) := by
    have h1 : b + n < a := by
      have h2 := Int.add_lt_add_left hn b
      rw [Int.add_comm b (a - b), Int.sub_add_cancel] at h2
      exact h2
    exact Int.sub_pos.mpr h1
  -- Extract k : Nat such that a - (b + n) = Int.ofNat (k + 1)
  have hk_ex : ∃ k : Nat, a - (b + n) = Int.ofNat (k + 1) := by
    cases hval : a - (b + n) with
    | ofNat m =>
      cases m with
      | zero => rw [hval] at hpos; exact absurd hpos (by decide)
      | succ k => exact ⟨k, rfl⟩
    | negSucc m =>
      rw [hval] at hpos
      exact absurd hpos (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero m)))
  obtain ⟨k, hk⟩ := hk_ex
  -- Build iso: shift.F (iterInt (b + n) X) ≅ iterInvNat k (iterInt a X)
  have hbn_eq : b + n + 1 = a - Int.ofNat k := by
    have h1 : a = (b + n) + Int.ofNat (k + 1) := by
      rw [← hk, Int.add_comm (b + n), Int.sub_add_cancel]
    have h2 : Int.ofNat (k + 1) = 1 + Int.ofNat k := by
      rw [Int.add_comm]
      rfl
    rw [h2, ← Int.add_assoc] at h1
    rw [h1, Int.add_sub_cancel]
  have hiso1 : CatIso T.toAdditiveCat
      ((T.shift.iterInt b).obj ((T.shift.iterInt n).obj X))
      ((T.shift.iterInt (b + n)).obj X) :=
    autoEquiv_iterInt_add_iso T.shift b n X
  have hiso2 : CatIso T.toAdditiveCat
      ((T.shift.iterInvNat k).obj ((T.shift.iterInt a).obj X))
      (T.shift.F.obj ((T.shift.iterInt (b + n)).obj X)) := by
    have hA := autoEquiv_iterInvNat_iterInt_iso T.shift k a X
    rw [← hbn_eq] at hA
    exact catIso_trans hA (catIso_symm (autoEquiv_F_iterInt_iso T.shift (b + n) X))
  have hge : t.geZero (T.shift.F.obj ((T.shift.iterInt (b + n)).obj X)) :=
    t.geZero_iso hiso2 (geZero_iterInvNat t k _ ha)
  have hcomp_zero : T.comp hiso1.hom ((T.shift.iterInt b).map f) = T.zero :=
    t.ortho ((T.shift.iterInt b).obj X) ((T.shift.iterInt (b + n)).obj X) hb hge _
  have hmap_zero : (T.shift.iterInt b).map f = T.zero := by
    have h1 := congrArg (T.comp hiso1.inv) hcomp_zero
    rw [← T.comp_assoc, hiso1.inv_hom, T.id_comp, T.comp_zero] at h1
    exact h1
  apply autoEquiv_iterInt_faithful T.shift b
  rw [hmap_zero, (T.shift.iterInt b).map_zero]

-- ============================================================================
-- General Triangulated Category Exactness Lemmas & Part (4)
-- ============================================================================

lemma tri_dist_comp_zero {T : TriangulatedCat}
    {A B C : T.Obj} {u : T.Hom A B} {v : T.Hom B C} {w : T.Hom C (T.shift.F.obj A)}
    (hd : T.Distinguished ⟨A, B, C, u, v, w⟩) : T.comp v u = T.zero := by
  have hid := T.tr1_id A
  obtain ⟨q, _, hq2, _⟩ := T.tr3_morph hid hd (T.id A) u (by rw [T.comp_id])
  rw [← hq2, T.comp_zero]

lemma tri_dist_hom_exact_left {T : TriangulatedCat}
    {A B C : T.Obj} {u : T.Hom A B} {v : T.Hom B C} {w : T.Hom C (T.shift.F.obj A)}
    (hd : T.Distinguished ⟨A, B, C, u, v, w⟩)
    {W : T.Obj} (φ : T.Hom W B) (hφ : T.comp v φ = T.zero) :
    ∃ ψ : T.Hom W A, T.comp u ψ = φ := by
  have hd_rot : T.Distinguished (rotTriangle ⟨A, B, C, u, v, w⟩) := (T.tr2_rot _).mp hd
  have hid_rot : T.Distinguished (rotTriangle ⟨W, W, T.zeroObj, T.id W, T.zero, T.zero⟩) :=
    (T.tr2_rot _).mp (T.tr1_id W)
  have hsq : T.comp (T.zero : T.Hom T.zeroObj C) (T.zero : T.Hom W T.zeroObj) = T.comp v φ := by
    rw [hφ, T.comp_zero]
  obtain ⟨ψ', _, _, hcomm⟩ := T.tr3_morph hid_rot hd_rot φ T.zero hsq
  dsimp only [rotTriangle] at hcomm
  erw [T.shift.F.map_id, addCat_comp_neg, addCat_neg_comp, T.comp_id] at hcomm
  have hcomm' : T.comp (T.shift.F.map u) ψ' = T.shift.F.map φ := by
    have h1 := congrArg T.neg hcomm
    rw [addCat_neg_neg, addCat_neg_neg] at h1
    exact h1.symm
  obtain ⟨ψ, hψ⟩ := autoEquiv_F_full T.shift ψ'
  refine ⟨ψ, autoEquiv_F_faithful T.shift ?_⟩
  rw [T.shift.F.map_comp, hψ]
  exact hcomm'

lemma tri_dist_zero_id_id (T : TriangulatedCat) (W : T.Obj) :
    T.Distinguished ⟨T.zeroObj, W, W, T.zero, T.id W, T.zero⟩ := by
  have h1 : T.Distinguished (rotTriangle (rotTriangle ⟨T.shift.inv.obj W, T.shift.inv.obj W, T.zeroObj,
      T.id (T.shift.inv.obj W), T.zero, T.zero⟩)) :=
    (T.tr2_rot _).mp ((T.tr2_rot _).mp (T.tr1_id (T.shift.inv.obj W)))
  dsimp only [rotTriangle] at h1
  let e : CatIso T.toAdditiveCat (T.shift.F.obj (T.shift.inv.obj W)) W := natIso_app T.shift.counit W
  let eNeg : CatIso T.toAdditiveCat (T.shift.F.obj (T.shift.inv.obj W)) W :=
    { hom := T.neg e.hom
      inv := T.neg e.inv
      hom_inv := by rw [addCat_comp_neg, addCat_neg_comp, addCat_neg_neg, e.hom_inv]
      inv_hom := by rw [addCat_comp_neg, addCat_neg_comp, addCat_neg_neg, e.inv_hom] }
  have hiso : TriangleIso
      ⟨T.zeroObj, T.shift.F.obj (T.shift.inv.obj W), T.shift.F.obj (T.shift.inv.obj W),
        T.zero, T.neg (T.shift.F.map (T.id (T.shift.inv.obj W))), T.neg (T.shift.F.map T.zero)⟩
      ⟨T.zeroObj, W, W, T.zero, T.id W, T.zero⟩ :=
    { isoX := catIso_refl T.toAdditiveCat T.zeroObj
      isoY := e
      isoZ := eNeg
      comm := ⟨by rw [T.comp_zero, T.zero_comp],
        by rw [T.shift.F.map_id, addCat_comp_neg, addCat_neg_comp, addCat_neg_neg, T.comp_id, T.id_comp],
        by rw [T.shift.F.map_zero, addCat_neg_zero, T.comp_zero, T.zero_comp]⟩ }
  exact T.tr1_iso hiso h1

lemma tri_dist_hom_exact_right {T : TriangulatedCat}
    {A B C : T.Obj} {u : T.Hom A B} {v : T.Hom B C} {w : T.Hom C (T.shift.F.obj A)}
    (hd : T.Distinguished ⟨A, B, C, u, v, w⟩)
    {W : T.Obj} (φ : T.Hom B W) (hφ : T.comp φ u = T.zero) :
    ∃ ψ : T.Hom C W, T.comp ψ v = φ := by
  have hsq : T.comp φ u = T.comp (T.zero : T.Hom T.zeroObj W) (T.zero : T.Hom A T.zeroObj) := by
    rw [hφ, T.comp_zero]
  obtain ⟨ψ, _, hcomm, _⟩ := T.tr3_morph hd (tri_dist_zero_id_id T W) T.zero φ hsq
  rw [T.id_comp] at hcomm
  exact ⟨ψ, hcomm⟩

lemma ftc_ge1_shift (F : FilteredTriangulatedCat) {X : F.tri.Obj}
    (hX : F.geZero (F.s.inv.obj X)) :
    F.geZero (F.s.inv.obj (F.tri.shift.F.obj X)) := by
  -- Build CatIso: shift.F (s.inv X) ≅ s.inv (shift.F X)
  have h1 : CatIso F.tri.toAdditiveCat
      (F.s.F.obj (F.tri.shift.F.obj (F.s.inv.obj X)))
      (F.tri.shift.F.obj X) :=
    catIso_trans (natIso_app F.s_comm_shift (F.s.inv.obj X))
      (catIso_map F.tri.shift.F (natIso_app F.s.counit X))
  have h2 : CatIso F.tri.toAdditiveCat
      (F.tri.shift.F.obj (F.s.inv.obj X))
      (F.s.inv.obj (F.tri.shift.F.obj X)) :=
    catIso_trans (natIso_app F.s.unit (F.tri.shift.F.obj (F.s.inv.obj X)))
      (catIso_map F.s.inv h1)
  exact F.geZero_iso h2 ((F.geZero_shift _).mp hX)

lemma part4_truncation_functoriality :
    ∀ (F : FilteredTriangulatedCat)
       (X Y X' X'' Y' Y'' : F.tri.Obj)
       (iX : F.tri.Hom X' X) (pX : F.tri.Hom X X'') (dX : F.tri.Hom X'' (F.tri.shift.F.obj X'))
       (iY : F.tri.Hom Y' Y) (pY : F.tri.Hom Y Y'') (dY : F.tri.Hom Y'' (F.tri.shift.F.obj Y')),
      F.geZero (F.s.inv.obj X') → F.leZero X'' →
      F.geZero (F.s.inv.obj Y') → F.leZero Y'' →
      F.tri.Distinguished ⟨X', X, X'', iX, pX, dX⟩ →
      F.tri.Distinguished ⟨Y', Y, Y'', iY, pY, dY⟩ →
      ∀ f : F.tri.Hom X Y,
        (∃! f' : F.tri.Hom X' Y', F.tri.comp iY f' = F.tri.comp f iX) ∧
        (∃! f'' : F.tri.Hom X'' Y'', F.tri.comp f'' pX = F.tri.comp pY f) := by
  intro F X Y X' X'' Y' Y'' iX pX dX iY pY dY hX' hX'' hY' hY'' hdX hdY f
  constructor
  · -- Existence & uniqueness of f'
    have hcomp0 : F.tri.comp pY (F.tri.comp f iX) = F.tri.zero :=
      F.ortho X' Y'' hX' hY'' _
    obtain ⟨f', hf'⟩ := tri_dist_hom_exact_left hdY (F.tri.comp f iX) hcomp0
    refine ⟨f', hf', fun g' hg' => ?_⟩
    have hdiff : F.tri.comp iY (F.tri.add g' (F.tri.neg f')) = F.tri.zero := by
      rw [F.tri.comp_add, addCat_comp_neg, hg', hf', addCat_add_right_neg]
    have hrot2 : F.tri.Distinguished (rotTriangle (rotTriangle ⟨Y', Y, Y'', iY, pY, dY⟩)) :=
      (F.tri.tr2_rot _).mp ((F.tri.tr2_rot _).mp hdY)
    have hsh0 : F.tri.comp (F.tri.neg (F.tri.shift.F.map iY))
        (F.tri.shift.F.map (F.tri.add g' (F.tri.neg f'))) = F.tri.zero := by
      rw [addCat_neg_comp, ← F.tri.shift.F.map_comp, hdiff, F.tri.shift.F.map_zero, addCat_neg_zero]
    obtain ⟨q, hq⟩ := tri_dist_hom_exact_left hrot2 (F.tri.shift.F.map (F.tri.add g' (F.tri.neg f'))) hsh0
    have hq0 : q = F.tri.zero := F.ortho (F.tri.shift.F.obj X') Y'' (ftc_ge1_shift F hX') hY'' q
    rw [hq0, F.tri.comp_zero] at hq
    have hsub0 : F.tri.add g' (F.tri.neg f') = F.tri.zero := by
      apply autoEquiv_F_faithful F.tri.shift
      rw [F.tri.shift.F.map_zero]
      exact hq.symm
    exact addCat_eq_of_sub_zero F.tri.toAdditiveCat hsub0
  · -- Existence & uniqueness of f''
    have hcomp0 : F.tri.comp (F.tri.comp pY f) iX = F.tri.zero :=
      F.ortho X' Y'' hX' hY'' _
    obtain ⟨f'', hf''⟩ := tri_dist_hom_exact_right hdX (F.tri.comp pY f) hcomp0
    refine ⟨f'', hf'', fun g'' hg'' => ?_⟩
    have hdiff : F.tri.comp (F.tri.add g'' (F.tri.neg f'')) pX = F.tri.zero := by
      rw [F.tri.add_comp, addCat_neg_comp, hg'', hf'', addCat_add_right_neg]
    have hrot1 : F.tri.Distinguished (rotTriangle ⟨X', X, X'', iX, pX, dX⟩) :=
      (F.tri.tr2_rot _).mp hdX
    obtain ⟨r, hr⟩ := tri_dist_hom_exact_right hrot1 (F.tri.add g'' (F.tri.neg f'')) hdiff
    have hr0 : r = F.tri.zero := F.ortho (F.tri.shift.F.obj X') Y'' (ftc_ge1_shift F hX') hY'' r
    rw [hr0, F.tri.zero_comp] at hr
    exact addCat_eq_of_sub_zero F.tri.toAdditiveCat hr.symm

-- ============================================================================
-- Part (5): Universal Non-Degeneracy / Negative Witness
-- ============================================================================

lemma part5_negative_witness :
    ∀ (F : FilteredTriangulatedCat) (E : F.tri.Obj),
      F.inHeart E → F.tri.id E ≠ F.tri.zero →
      (¬ IsIso (F.alpha.app E)) ∧ ¬ (∀ X : F.tri.Obj, F.geZero X ∧ F.leZero X) := by
  intro F E ⟨hgeE, hleE⟩ hne
  constructor
  · rintro ⟨g, _, hgi⟩
    have hge1 : F.geZero (F.s.inv.obj (F.s.F.obj E)) :=
      F.geZero_iso (natIso_app F.s.unit E) hgeE
    have hg0 : g = F.tri.zero := F.ortho (F.s.F.obj E) E hge1 hleE g
    rw [hg0, F.tri.zero_comp] at hgi
    exact hne hgi.symm
  · intro hall
    have hid0 : F.tri.id E = F.tri.zero :=
      F.ortho E E (hall (F.s.inv.obj E)).1 hleE (F.tri.id E)
    exact hne hid0


-- ============================================================================
-- Section 2: Filtered Matrix Algebra & Boundedly Filtered 1-Periodic Complexes
-- ============================================================================

lemma cring_add_zero (k : CRing) (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

lemma cring_add_right_neg (k : CRing) (a : k.Carrier) : k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

lemma cring_add_left_cancel (k : CRing) {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
  exact h1

lemma cring_neg_eq (k : CRing) {a b : k.Carrier} (h : k.add a b = k.zero) : b = k.neg a := by
  apply cring_add_left_cancel k (a := a)
  rw [h, cring_add_right_neg]

lemma cring_neg_neg (k : CRing) (a : k.Carrier) : k.neg (k.neg a) = a :=
  (cring_neg_eq k (k.add_left_neg a)).symm

lemma cring_neg_zero (k : CRing) : k.neg k.zero = k.zero :=
  (cring_neg_eq k (k.zero_add k.zero)).symm

lemma cring_neg_add (k : CRing) (a b : k.Carrier) :
    k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := by
  symm
  apply cring_neg_eq k
  rw [k.add_assoc, ← k.add_assoc b, k.add_comm b (k.neg a), k.add_assoc (k.neg a),
      cring_add_right_neg, cring_add_zero, cring_add_right_neg]

lemma cring_mul_one (k : CRing) (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

lemma cring_right_distrib (k : CRing) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

lemma cring_mul_zero (k : CRing) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h := k.left_distrib a k.zero k.zero
  rw [k.zero_add] at h
  apply cring_add_left_cancel k (a := k.mul a k.zero)
  rw [cring_add_zero]
  exact h.symm

lemma cring_zero_mul (k : CRing) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, cring_mul_zero]

lemma cring_mul_neg (k : CRing) (a b : k.Carrier) :
    k.mul a (k.neg b) = k.neg (k.mul a b) := by
  apply cring_neg_eq k
  rw [← k.left_distrib, cring_add_right_neg, cring_mul_zero]

lemma cring_neg_mul (k : CRing) (a b : k.Carrier) :
    k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, cring_mul_neg, k.mul_comm]

-- Constructive finite sums over Fin n

def finSum (k : CRing) : ∀ {n : Nat}, (Fin n → k.Carrier) → k.Carrier
  | 0, _ => k.zero
  | n + 1, f => k.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum k (fun i => f i.succ))

lemma finSum_congr (k : CRing) : ∀ {n : Nat} {f g : Fin n → k.Carrier},
    (∀ i, f i = g i) → finSum k f = finSum k g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    dsimp only [finSum]
    rw [h ⟨0, _⟩, finSum_congr k (fun i => h i.succ)]

lemma finSum_zero (k : CRing) : ∀ (n : Nat), finSum k (n := n) (fun _ => k.zero) = k.zero
  | 0 => rfl
  | n + 1 => by dsimp only [finSum]; rw [finSum_zero k n, k.zero_add]

lemma finSum_add (k : CRing) : ∀ {n : Nat} (f g : Fin n → k.Carrier),
    finSum k (fun i => k.add (f i) (g i)) = k.add (finSum k f) (finSum k g)
  | 0, _, _ => (k.zero_add k.zero).symm
  | _ + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_add k, k.add_assoc, ← k.add_assoc (g ⟨0, _⟩),
        k.add_comm (g ⟨0, _⟩) (finSum k _), k.add_assoc (finSum k _), ← k.add_assoc]

lemma finSum_neg (k : CRing) : ∀ {n : Nat} (f : Fin n → k.Carrier),
    finSum k (fun i => k.neg (f i)) = k.neg (finSum k f)
  | 0, _ => (cring_neg_zero k).symm
  | _ + 1, f => by
    dsimp only [finSum]
    rw [finSum_neg k, cring_neg_add]

lemma finSum_mul_left (k : CRing) : ∀ {n : Nat} (c : k.Carrier) (f : Fin n → k.Carrier),
    k.mul c (finSum k f) = finSum k (fun i => k.mul c (f i))
  | 0, c, _ => cring_mul_zero k c
  | _ + 1, c, f => by
    dsimp only [finSum]
    rw [k.left_distrib, finSum_mul_left k]

lemma finSum_mul_right (k : CRing) : ∀ {n : Nat} (f : Fin n → k.Carrier) (c : k.Carrier),
    k.mul (finSum k f) c = finSum k (fun i => k.mul (f i) c)
  | 0, _, c => cring_zero_mul k c
  | _ + 1, f, c => by
    dsimp only [finSum]
    rw [cring_right_distrib, finSum_mul_right k]

lemma finSum_comm (k : CRing) : ∀ {m n : Nat} (f : Fin m → Fin n → k.Carrier),
    finSum k (fun i => finSum k (fun j => f i j)) =
      finSum k (fun j => finSum k (fun i => f i j))
  | 0, n, _ => (finSum_zero k n).symm
  | _ + 1, _, f => by
    dsimp only [finSum]
    rw [finSum_comm k, ← finSum_add k]

lemma finSum_single (k : CRing) : ∀ {n : Nat} (j : Fin n) (f : Fin n → k.Carrier),
    (∀ i : Fin n, i ≠ j → f i = k.zero) → finSum k f = f j
  | 0, j, _, _ => Fin.elim0 j
  | n + 1, ⟨0, _⟩, f, h => by
    dsimp only [finSum]
    have hrest : finSum k (fun i : Fin n => f i.succ) = k.zero := by
      rw [finSum_congr k (fun i => h i.succ (fun heq => Nat.succ_ne_zero i.val (congrArg Fin.val heq)))]
      exact finSum_zero k n
    rw [hrest, cring_add_zero]
  | n + 1, ⟨j + 1, hj⟩, f, h => by
    dsimp only [finSum]
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = k.zero :=
      h ⟨0, Nat.zero_lt_succ n⟩ (fun heq => Nat.succ_ne_zero j (congrArg Fin.val heq).symm)
    rw [h0, k.zero_add]
    exact finSum_single k ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun i => f i.succ)
      (fun i hi => h i.succ (fun heq => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))))

-- Filtered matrices over CRing k on finite degree lists X, Y : List Int

structure FilMat (k : CRing) (X Y : List Int) where
  entry : Fin Y.length → Fin X.length → k.Carrier
  filt : ∀ (i : Fin Y.length) (j : Fin X.length), Y[i] < X[j] → entry i j = k.zero

lemma filMat_ext {k : CRing} {X Y : List Int} {f g : FilMat k X Y}
    (h : ∀ i j, f.entry i j = g.entry i j) : f = g := by
  cases f with
  | mk fe ff =>
    cases g with
    | mk ge gf =>
      have he : fe = ge := funext fun i => funext fun j => h i j
      subst he
      rfl

def FilMat.id (k : CRing) (X : List Int) : FilMat k X X where
  entry i j := if i.val = j.val then k.one else k.zero
  filt i j hlt := by
    have hne : i.val ≠ j.val := by
      intro heq
      have hij : i = j := Fin.ext heq
      subst hij
      exact Int.lt_irrefl _ hlt
    simp [hne]

def FilMat.zero (k : CRing) (X Y : List Int) : FilMat k X Y where
  entry _ _ := k.zero
  filt _ _ _ := rfl

def FilMat.add {k : CRing} {X Y : List Int} (f g : FilMat k X Y) : FilMat k X Y where
  entry i j := k.add (f.entry i j) (g.entry i j)
  filt i j hlt := by rw [f.filt i j hlt, g.filt i j hlt, k.zero_add]

def FilMat.neg {k : CRing} {X Y : List Int} (f : FilMat k X Y) : FilMat k X Y where
  entry i j := k.neg (f.entry i j)
  filt i j hlt := by rw [f.filt i j hlt, cring_neg_zero]

def FilMat.comp {k : CRing} {X Y Z : List Int}
    (g : FilMat k Y Z) (f : FilMat k X Y) : FilMat k X Z where
  entry i j := finSum k (fun r => k.mul (g.entry i r) (f.entry r j))
  filt i j hlt := by
    rw [finSum_congr k (fun r => by
      rcases Decidable.em (Z[i] < Y[r]) with h1 | h1
      · rw [g.filt i r h1, cring_zero_mul]
      · have h2 : Y[r] < X[j] := Int.lt_of_le_of_lt (Int.not_lt.mp h1) hlt
        rw [f.filt r j h2, cring_mul_zero])]
    exact finSum_zero k Y.length

lemma filMat_id_comp {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.comp (FilMat.id k Y) f = f := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (if i.val = r.val then k.one else k.zero) (f.entry r j)) = f.entry i j
  rw [finSum_single k i _ (fun r hr => by
    have hne : i.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
    simp [hne, cring_zero_mul])]
  simp [k.one_mul]

lemma filMat_comp_id {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.comp f (FilMat.id k X) = f := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (f.entry i r) (if r.val = j.val then k.one else k.zero)) = f.entry i j
  rw [finSum_single k j _ (fun r hr => by
    have hne : r.val ≠ j.val := fun heq => hr (Fin.ext heq)
    simp [hne, cring_mul_zero])]
  simp [cring_mul_one]

lemma filMat_comp_assoc {k : CRing} {W X Y Z : List Int}
    (h : FilMat k Y Z) (g : FilMat k X Y) (f : FilMat k W X) :
    FilMat.comp (FilMat.comp h g) f = FilMat.comp h (FilMat.comp g f) := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (finSum k (fun s => k.mul (h.entry i s) (g.entry s r))) (f.entry r j)) =
    finSum k (fun s => k.mul (h.entry i s) (finSum k (fun r => k.mul (g.entry s r) (f.entry r j))))
  trans finSum k (fun r => finSum k (fun s => k.mul (k.mul (h.entry i s) (g.entry s r)) (f.entry r j)))
  · exact finSum_congr k fun r => finSum_mul_right k _ _
  · rw [finSum_comm k]
    apply finSum_congr k; intro s
    rw [finSum_mul_left k]
    exact finSum_congr k fun r => k.mul_assoc _ _ _

lemma filMat_add_assoc {k : CRing} {X Y : List Int} (f g h : FilMat k X Y) :
    FilMat.add (FilMat.add f g) h = FilMat.add f (FilMat.add g h) :=
  filMat_ext fun _ _ => k.add_assoc _ _ _

lemma filMat_zero_add {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.add (FilMat.zero k X Y) f = f :=
  filMat_ext fun _ _ => k.zero_add _

lemma filMat_add_zero {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.add f (FilMat.zero k X Y) = f :=
  filMat_ext fun _ _ => cring_add_zero k _

lemma filMat_add_left_neg {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.add (FilMat.neg f) f = FilMat.zero k X Y :=
  filMat_ext fun _ _ => k.add_left_neg _

lemma filMat_add_right_neg {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.add f (FilMat.neg f) = FilMat.zero k X Y :=
  filMat_ext fun _ _ => cring_add_right_neg k _

lemma filMat_add_comm {k : CRing} {X Y : List Int} (f g : FilMat k X Y) :
    FilMat.add f g = FilMat.add g f :=
  filMat_ext fun _ _ => k.add_comm _ _

lemma filMat_neg_neg {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.neg (FilMat.neg f) = f :=
  filMat_ext fun _ _ => cring_neg_neg k _

lemma filMat_neg_zero {k : CRing} {X Y : List Int} :
    FilMat.neg (FilMat.zero k X Y) = FilMat.zero k X Y :=
  filMat_ext fun _ _ => cring_neg_zero k

lemma filMat_neg_add {k : CRing} {X Y : List Int} (f g : FilMat k X Y) :
    FilMat.neg (FilMat.add f g) = FilMat.add (FilMat.neg f) (FilMat.neg g) :=
  filMat_ext fun _ _ => cring_neg_add k _ _

lemma filMat_comp_add {k : CRing} {X Y Z : List Int}
    (h : FilMat k Y Z) (f g : FilMat k X Y) :
    FilMat.comp h (FilMat.add f g) = FilMat.add (FilMat.comp h f) (FilMat.comp h g) := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (h.entry i r) (k.add (f.entry r j) (g.entry r j))) = _
  rw [finSum_congr k (fun r => k.left_distrib _ _ _), finSum_add k]; rfl

lemma filMat_add_comp {k : CRing} {X Y Z : List Int}
    (g h : FilMat k Y Z) (f : FilMat k X Y) :
    FilMat.comp (FilMat.add g h) f = FilMat.add (FilMat.comp g f) (FilMat.comp h f) := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (k.add (g.entry i r) (h.entry i r)) (f.entry r j)) = _
  rw [finSum_congr k (fun r => cring_right_distrib k _ _ _), finSum_add k]; rfl

lemma filMat_comp_zero {k : CRing} {X Y Z : List Int} (h : FilMat k Y Z) :
    FilMat.comp h (FilMat.zero k X Y) = FilMat.zero k X Z := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (h.entry i r) k.zero) = k.zero
  rw [finSum_congr k (fun r => cring_mul_zero k _), finSum_zero k]

lemma filMat_zero_comp {k : CRing} {X Y Z : List Int} (f : FilMat k X Y) :
    FilMat.comp (FilMat.zero k Y Z) f = FilMat.zero k X Z := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul k.zero (f.entry r j)) = k.zero
  rw [finSum_congr k (fun r => cring_zero_mul k _), finSum_zero k]

lemma filMat_comp_neg {k : CRing} {X Y Z : List Int}
    (g : FilMat k Y Z) (f : FilMat k X Y) :
    FilMat.comp g (FilMat.neg f) = FilMat.neg (FilMat.comp g f) := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (g.entry i r) (k.neg (f.entry r j))) = _
  rw [finSum_congr k (fun r => cring_mul_neg k _ _), finSum_neg k]; rfl

lemma filMat_neg_comp {k : CRing} {X Y Z : List Int}
    (g : FilMat k Y Z) (f : FilMat k X Y) :
    FilMat.comp (FilMat.neg g) f = FilMat.neg (FilMat.comp g f) := by
  apply filMat_ext; intro i j
  change finSum k (fun r => k.mul (k.neg (g.entry i r)) (f.entry r j)) = _
  rw [finSum_congr k (fun r => cring_neg_mul k _ _), finSum_neg k]; rfl

-- Block matrix helpers for X ++ Y

def finAppendLeft {X Y : List Int} (i : Fin X.length) : Fin (X ++ Y).length :=
  ⟨i.val, by rw [List.length_append]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

def finAppendRight {X Y : List Int} (j : Fin Y.length) : Fin (X ++ Y).length :=
  ⟨X.length + j.val, by rw [List.length_append]; exact Nat.add_lt_add_left j.isLt X.length⟩

def FilMat.inl (k : CRing) (X Y : List Int) : FilMat k X (X ++ Y) where
  entry i j := if i.val = j.val then k.one else k.zero
  filt i j hlt := by
    have hne : i.val ≠ j.val := by
      intro heq
      have hltX : i.val < X.length := heq ▸ j.isLt
      have hget : (X ++ Y)[i] = X[j] := by
        change (X ++ Y)[i.val] = X[j.val]
        rw [List.getElem_append_left hltX]
        congr 1
      rw [hget] at hlt
      exact Int.lt_irrefl _ hlt
    simp [hne]

def FilMat.inr (k : CRing) (X Y : List Int) : FilMat k Y (X ++ Y) where
  entry i j := if i.val = X.length + j.val then k.one else k.zero
  filt i j hlt := by
    have hne : i.val ≠ X.length + j.val := by
      intro heq
      have hge : X.length ≤ i.val := heq ▸ Nat.le_add_right X.length j.val
      have hget : (X ++ Y)[i] = Y[j] := by
        change (X ++ Y)[i.val] = Y[j.val]
        rw [List.getElem_append_right hge]
        congr 1
        rw [heq, Nat.add_sub_cancel_left]
      rw [hget] at hlt
      exact Int.lt_irrefl _ hlt
    simp [hne]

def FilMat.fst (k : CRing) (X Y : List Int) : FilMat k (X ++ Y) X where
  entry i j := if i.val = j.val then k.one else k.zero
  filt i j hlt := by
    have hne : i.val ≠ j.val := by
      intro heq
      have hltX : j.val < X.length := heq ▸ i.isLt
      have hget : (X ++ Y)[j] = X[i] := by
        change (X ++ Y)[j.val] = X[i.val]
        rw [List.getElem_append_left hltX]
        congr 1
        exact heq.symm
      rw [hget] at hlt
      exact Int.lt_irrefl _ hlt
    simp [hne]

def FilMat.snd (k : CRing) (X Y : List Int) : FilMat k (X ++ Y) Y where
  entry i j := if X.length + i.val = j.val then k.one else k.zero
  filt i j hlt := by
    have hne : X.length + i.val ≠ j.val := by
      intro heq
      have hge : X.length ≤ j.val := heq ▸ Nat.le_add_right X.length i.val
      have hget : (X ++ Y)[j] = Y[i] := by
        change (X ++ Y)[j.val] = Y[i.val]
        rw [List.getElem_append_right hge]
        congr 1
        rw [← heq, Nat.add_sub_cancel_left]
      rw [hget] at hlt
      exact Int.lt_irrefl _ hlt
    simp [hne]

lemma filMat_fst_inl (k : CRing) (X Y : List Int) :
    FilMat.comp (FilMat.fst k X Y) (FilMat.inl k X Y) = FilMat.id k X := by
  apply filMat_ext; intro i j
  change finSum k (fun r : Fin (X ++ Y).length =>
    k.mul (if i.val = r.val then k.one else k.zero) (if r.val = j.val then k.one else k.zero)) =
    if i.val = j.val then k.one else k.zero
  rw [finSum_single k (finAppendLeft i) _ (fun r hr => by
    have hne : i.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
    simp [hne, cring_zero_mul])]
  dsimp only [finAppendLeft]
  simp only [ite_true]
  rcases Decidable.em (i.val = j.val) with h | h
  · simp [h, k.one_mul]
  · simp [h, cring_mul_zero]

lemma filMat_fst_inr (k : CRing) (X Y : List Int) :
    FilMat.comp (FilMat.fst k X Y) (FilMat.inr k X Y) = FilMat.zero k Y X := by
  apply filMat_ext; intro i j
  change finSum k (fun r : Fin (X ++ Y).length =>
    k.mul (if i.val = r.val then k.one else k.zero) (if r.val = X.length + j.val then k.one else k.zero)) = k.zero
  rw [finSum_congr k (g := fun _ => k.zero) (fun r => by
    rcases Decidable.em (i.val = r.val) with h | h
    · have hne : r.val ≠ X.length + j.val := by
        intro heq
        have hlt : X.length + j.val < X.length := heq ▸ h ▸ i.isLt
        exact Nat.not_lt.mpr (Nat.le_add_right X.length j.val) hlt
      simp [h, hne, cring_mul_zero]
    · simp [h, cring_zero_mul])]
  exact finSum_zero k _

lemma filMat_snd_inl (k : CRing) (X Y : List Int) :
    FilMat.comp (FilMat.snd k X Y) (FilMat.inl k X Y) = FilMat.zero k X Y := by
  apply filMat_ext; intro i j
  change finSum k (fun r : Fin (X ++ Y).length =>
    k.mul (if X.length + i.val = r.val then k.one else k.zero) (if r.val = j.val then k.one else k.zero)) = k.zero
  rw [finSum_congr k (g := fun _ => k.zero) (fun r => by
    rcases Decidable.em (X.length + i.val = r.val) with h | h
    · have hne : r.val ≠ j.val := by
        intro heq
        have hlt : X.length + i.val < X.length := h.trans heq ▸ j.isLt
        exact Nat.not_lt.mpr (Nat.le_add_right X.length i.val) hlt
      simp [h, hne, cring_mul_zero]
    · simp [h, cring_zero_mul])]
  exact finSum_zero k _

lemma filMat_snd_inr (k : CRing) (X Y : List Int) :
    FilMat.comp (FilMat.snd k X Y) (FilMat.inr k X Y) = FilMat.id k Y := by
  apply filMat_ext; intro i j
  change finSum k (fun r : Fin (X ++ Y).length =>
    k.mul (if X.length + i.val = r.val then k.one else k.zero) (if r.val = X.length + j.val then k.one else k.zero)) =
    if i.val = j.val then k.one else k.zero
  rw [finSum_single k (finAppendRight i) _ (fun r hr => by
    have hne : X.length + i.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
    simp [hne, cring_zero_mul])]
  dsimp only [finAppendRight]
  simp only [ite_true]
  rcases Decidable.em (i.val = j.val) with h | h
  · simp [h, k.one_mul]
  · simp [h, cring_mul_zero]

lemma filMat_biprod_id (k : CRing) (X Y : List Int) :
    FilMat.add (FilMat.comp (FilMat.inl k X Y) (FilMat.fst k X Y))
               (FilMat.comp (FilMat.inr k X Y) (FilMat.snd k X Y)) = FilMat.id k (X ++ Y) := by
  apply filMat_ext; intro i j
  change k.add
    (finSum k (fun r : Fin X.length => k.mul (if i.val = r.val then k.one else k.zero) (if r.val = j.val then k.one else k.zero)))
    (finSum k (fun s : Fin Y.length => k.mul (if i.val = X.length + s.val then k.one else k.zero) (if X.length + s.val = j.val then k.one else k.zero))) =
    if i.val = j.val then k.one else k.zero
  rcases Decidable.em (i.val < X.length) with hi | hi
  · have hS2 : finSum k (fun s : Fin Y.length =>
        k.mul (if i.val = X.length + s.val then k.one else k.zero) (if X.length + s.val = j.val then k.one else k.zero)) = k.zero := by
      rw [finSum_congr k (g := fun _ => k.zero) (fun s => by
        have hne : i.val ≠ X.length + s.val := fun heq =>
          Nat.not_lt.mpr (Nat.le_add_right X.length s.val) (heq ▸ hi)
        simp [hne, cring_zero_mul])]
      exact finSum_zero k _
    rw [hS2, cring_add_zero]
    rw [finSum_single k ⟨i.val, hi⟩ _ (fun r hr => by
      have hne : i.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
      simp [hne, cring_zero_mul])]
    simp only [ite_true]
    rcases Decidable.em (i.val = j.val) with h | h
    · simp [h, k.one_mul]
    · simp [h, cring_mul_zero]
  · have hge : X.length ≤ i.val := Nat.not_lt.mp hi
    have hS1 : finSum k (fun r : Fin X.length =>
        k.mul (if i.val = r.val then k.one else k.zero) (if r.val = j.val then k.one else k.zero)) = k.zero := by
      rw [finSum_congr k (g := fun _ => k.zero) (fun r => by
        have hne : i.val ≠ r.val := fun heq => hi (heq ▸ r.isLt)
        simp [hne, cring_zero_mul])]
      exact finSum_zero k _
    rw [hS1, k.zero_add]
    have hsubLt : i.val - X.length < Y.length := by
      have hlen : i.val < X.length + Y.length := by rw [← List.length_append]; exact i.isLt
      exact Nat.sub_lt_left_of_lt_add hge hlen
    rw [finSum_single k ⟨i.val - X.length, hsubLt⟩ _ (fun s hs => by
      have hne : i.val ≠ X.length + s.val := by
        intro heq
        apply hs
        apply Fin.ext
        change s.val = i.val - X.length
        rw [heq, Nat.add_sub_cancel_left]
      simp [hne, cring_zero_mul])]
    have hadd : X.length + (i.val - X.length) = i.val := Nat.add_sub_of_le hge
    simp only [hadd, ite_true]
    rcases Decidable.em (i.val = j.val) with h | h
    · simp [h, k.one_mul]
    · simp [h, cring_mul_zero]

-- Universal block matrix constructors (built purely from inl/inr/fst/snd!)

def blockMat {k : CRing} {X₁ X₂ Y₁ Y₂ : List Int}
    (a : FilMat k X₁ Y₁) (b : FilMat k X₂ Y₁)
    (c : FilMat k X₁ Y₂) (d : FilMat k X₂ Y₂) : FilMat k (X₁ ++ X₂) (Y₁ ++ Y₂) :=
  FilMat.add
    (FilMat.add (FilMat.comp (FilMat.inl k Y₁ Y₂) (FilMat.comp a (FilMat.fst k X₁ X₂)))
                (FilMat.comp (FilMat.inl k Y₁ Y₂) (FilMat.comp b (FilMat.snd k X₁ X₂))))
    (FilMat.add (FilMat.comp (FilMat.inr k Y₁ Y₂) (FilMat.comp c (FilMat.fst k X₁ X₂)))
                (FilMat.comp (FilMat.inr k Y₁ Y₂) (FilMat.comp d (FilMat.snd k X₁ X₂))))

def colMat {k : CRing} {X Y₁ Y₂ : List Int}
    (a : FilMat k X Y₁) (b : FilMat k X Y₂) : FilMat k X (Y₁ ++ Y₂) :=
  FilMat.add (FilMat.comp (FilMat.inl k Y₁ Y₂) a) (FilMat.comp (FilMat.inr k Y₁ Y₂) b)

def rowMat {k : CRing} {X₁ X₂ Y : List Int}
    (a : FilMat k X₁ Y) (b : FilMat k X₂ Y) : FilMat k (X₁ ++ X₂) Y :=
  FilMat.add (FilMat.comp a (FilMat.fst k X₁ X₂)) (FilMat.comp b (FilMat.snd k X₁ X₂))

lemma filMat_biprod_ext_left {k : CRing} {X₁ X₂ Y : List Int}
    {f g : FilMat k (X₁ ++ X₂) Y}
    (h1 : FilMat.comp f (FilMat.inl k X₁ X₂) = FilMat.comp g (FilMat.inl k X₁ X₂))
    (h2 : FilMat.comp f (FilMat.inr k X₁ X₂) = FilMat.comp g (FilMat.inr k X₁ X₂)) :
    f = g := by
  calc f = FilMat.comp f (FilMat.id k (X₁ ++ X₂)) := (filMat_comp_id f).symm
    _ = FilMat.comp f (FilMat.add (FilMat.comp (FilMat.inl k X₁ X₂) (FilMat.fst k X₁ X₂))
                                  (FilMat.comp (FilMat.inr k X₁ X₂) (FilMat.snd k X₁ X₂))) := by
          rw [filMat_biprod_id]
    _ = FilMat.add (FilMat.comp (FilMat.comp f (FilMat.inl k X₁ X₂)) (FilMat.fst k X₁ X₂))
                   (FilMat.comp (FilMat.comp f (FilMat.inr k X₁ X₂)) (FilMat.snd k X₁ X₂)) := by
          rw [filMat_comp_add, filMat_comp_assoc, filMat_comp_assoc]
    _ = FilMat.add (FilMat.comp (FilMat.comp g (FilMat.inl k X₁ X₂)) (FilMat.fst k X₁ X₂))
                   (FilMat.comp (FilMat.comp g (FilMat.inr k X₁ X₂)) (FilMat.snd k X₁ X₂)) := by
          rw [h1, h2]
    _ = FilMat.comp g (FilMat.add (FilMat.comp (FilMat.inl k X₁ X₂) (FilMat.fst k X₁ X₂))
                                  (FilMat.comp (FilMat.inr k X₁ X₂) (FilMat.snd k X₁ X₂))) := by
          rw [filMat_comp_add, filMat_comp_assoc, filMat_comp_assoc]
    _ = g := by rw [filMat_biprod_id, filMat_comp_id]

lemma filMat_biprod_ext_right {k : CRing} {X Y₁ Y₂ : List Int}
    {f g : FilMat k X (Y₁ ++ Y₂)}
    (h1 : FilMat.comp (FilMat.fst k Y₁ Y₂) f = FilMat.comp (FilMat.fst k Y₁ Y₂) g)
    (h2 : FilMat.comp (FilMat.snd k Y₁ Y₂) f = FilMat.comp (FilMat.snd k Y₁ Y₂) g) :
    f = g := by
  calc f = FilMat.comp (FilMat.id k (Y₁ ++ Y₂)) f := (filMat_id_comp f).symm
    _ = FilMat.comp (FilMat.add (FilMat.comp (FilMat.inl k Y₁ Y₂) (FilMat.fst k Y₁ Y₂))
                                (FilMat.comp (FilMat.inr k Y₁ Y₂) (FilMat.snd k Y₁ Y₂))) f := by
          rw [filMat_biprod_id]
    _ = FilMat.add (FilMat.comp (FilMat.inl k Y₁ Y₂) (FilMat.comp (FilMat.fst k Y₁ Y₂) f))
                   (FilMat.comp (FilMat.inr k Y₁ Y₂) (FilMat.comp (FilMat.snd k Y₁ Y₂) f)) := by
          rw [filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc]
    _ = FilMat.add (FilMat.comp (FilMat.inl k Y₁ Y₂) (FilMat.comp (FilMat.fst k Y₁ Y₂) g))
                   (FilMat.comp (FilMat.inr k Y₁ Y₂) (FilMat.comp (FilMat.snd k Y₁ Y₂) g)) := by
          rw [h1, h2]
    _ = FilMat.comp (FilMat.add (FilMat.comp (FilMat.inl k Y₁ Y₂) (FilMat.fst k Y₁ Y₂))
                                (FilMat.comp (FilMat.inr k Y₁ Y₂) (FilMat.snd k Y₁ Y₂))) g := by
          rw [filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc]
    _ = g := by rw [filMat_biprod_id, filMat_id_comp]

lemma blockMat_fst_inl {k : CRing} {X₁ X₂ Y₁ Y₂ : List Int}
    (a : FilMat k X₁ Y₁) (b : FilMat k X₂ Y₁) (c : FilMat k X₁ Y₂) (d : FilMat k X₂ Y₂) :
    FilMat.comp (FilMat.fst k Y₁ Y₂) (FilMat.comp (blockMat a b c d) (FilMat.inl k X₁ X₂)) = a := by
  unfold blockMat
  simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
             filMat_fst_inl, filMat_snd_inl, filMat_comp_id, filMat_comp_zero, filMat_add_zero]
  simp only [← filMat_comp_assoc, filMat_fst_inl, filMat_fst_inr, filMat_id_comp, filMat_zero_comp,
             filMat_add_zero]

lemma blockMat_fst_inr {k : CRing} {X₁ X₂ Y₁ Y₂ : List Int}
    (a : FilMat k X₁ Y₁) (b : FilMat k X₂ Y₁) (c : FilMat k X₁ Y₂) (d : FilMat k X₂ Y₂) :
    FilMat.comp (FilMat.fst k Y₁ Y₂) (FilMat.comp (blockMat a b c d) (FilMat.inr k X₁ X₂)) = b := by
  unfold blockMat
  simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
             filMat_fst_inr, filMat_snd_inr, filMat_comp_id, filMat_comp_zero, filMat_zero_add]
  simp only [← filMat_comp_assoc, filMat_fst_inl, filMat_fst_inr, filMat_id_comp, filMat_zero_comp,
             filMat_add_zero]

lemma blockMat_snd_inl {k : CRing} {X₁ X₂ Y₁ Y₂ : List Int}
    (a : FilMat k X₁ Y₁) (b : FilMat k X₂ Y₁) (c : FilMat k X₁ Y₂) (d : FilMat k X₂ Y₂) :
    FilMat.comp (FilMat.snd k Y₁ Y₂) (FilMat.comp (blockMat a b c d) (FilMat.inl k X₁ X₂)) = c := by
  unfold blockMat
  simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
             filMat_fst_inl, filMat_snd_inl, filMat_comp_id, filMat_comp_zero, filMat_add_zero]
  simp only [← filMat_comp_assoc, filMat_snd_inl, filMat_snd_inr, filMat_id_comp, filMat_zero_comp,
             filMat_zero_add]

lemma blockMat_snd_inr {k : CRing} {X₁ X₂ Y₁ Y₂ : List Int}
    (a : FilMat k X₁ Y₁) (b : FilMat k X₂ Y₁) (c : FilMat k X₁ Y₂) (d : FilMat k X₂ Y₂) :
    FilMat.comp (FilMat.snd k Y₁ Y₂) (FilMat.comp (blockMat a b c d) (FilMat.inr k X₁ X₂)) = d := by
  unfold blockMat
  simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
             filMat_fst_inr, filMat_snd_inr, filMat_comp_id, filMat_comp_zero, filMat_zero_add]
  simp only [← filMat_comp_assoc, filMat_snd_inl, filMat_snd_inr, filMat_id_comp, filMat_zero_comp,
             filMat_zero_add]

lemma blockMat_comp {k : CRing} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : List Int}
    (a₁ : FilMat k Y₁ Z₁) (b₁ : FilMat k Y₂ Z₁) (c₁ : FilMat k Y₁ Z₂) (d₁ : FilMat k Y₂ Z₂)
    (a₂ : FilMat k X₁ Y₁) (b₂ : FilMat k X₂ Y₁) (c₂ : FilMat k X₁ Y₂) (d₂ : FilMat k X₂ Y₂) :
    FilMat.comp (blockMat a₁ b₁ c₁ d₁) (blockMat a₂ b₂ c₂ d₂) =
      blockMat (FilMat.add (FilMat.comp a₁ a₂) (FilMat.comp b₁ c₂))
               (FilMat.add (FilMat.comp a₁ b₂) (FilMat.comp b₁ d₂))
               (FilMat.add (FilMat.comp c₁ a₂) (FilMat.comp d₁ c₂))
               (FilMat.add (FilMat.comp c₁ b₂) (FilMat.comp d₁ d₂)) := by
  apply filMat_biprod_ext_right
  · apply filMat_biprod_ext_left
    · simp only [filMat_comp_assoc]; rw [blockMat_fst_inl]
      unfold blockMat
      simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
                 filMat_fst_inl, filMat_snd_inl, filMat_comp_id, filMat_comp_zero, filMat_add_zero]
      simp only [← filMat_comp_assoc, filMat_fst_inl, filMat_fst_inr, filMat_snd_inl, filMat_snd_inr,
                 filMat_id_comp, filMat_zero_comp, filMat_comp_zero, filMat_add_zero, filMat_zero_add]
    · simp only [filMat_comp_assoc]; rw [blockMat_fst_inr]
      unfold blockMat
      simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
                 filMat_fst_inr, filMat_snd_inr, filMat_comp_id, filMat_comp_zero, filMat_zero_add]
      simp only [← filMat_comp_assoc, filMat_fst_inl, filMat_fst_inr, filMat_snd_inl, filMat_snd_inr,
                 filMat_id_comp, filMat_zero_comp, filMat_comp_zero, filMat_add_zero, filMat_zero_add]
  · apply filMat_biprod_ext_left
    · simp only [filMat_comp_assoc]; rw [blockMat_snd_inl]
      unfold blockMat
      simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
                 filMat_fst_inl, filMat_snd_inl, filMat_comp_id, filMat_comp_zero, filMat_add_zero]
      simp only [← filMat_comp_assoc, filMat_fst_inl, filMat_fst_inr, filMat_snd_inl, filMat_snd_inr,
                 filMat_id_comp, filMat_zero_comp, filMat_comp_zero, filMat_add_zero, filMat_zero_add]
    · simp only [filMat_comp_assoc]; rw [blockMat_snd_inr]
      unfold blockMat
      simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc,
                 filMat_fst_inr, filMat_snd_inr, filMat_comp_id, filMat_comp_zero, filMat_zero_add]
      simp only [← filMat_comp_assoc, filMat_fst_inl, filMat_fst_inr, filMat_snd_inl, filMat_snd_inr,
                 filMat_id_comp, filMat_zero_comp, filMat_comp_zero, filMat_add_zero, filMat_zero_add]

lemma blockMat_add {k : CRing} {X₁ X₂ Y₁ Y₂ : List Int}
    (a₁ : FilMat k X₁ Y₁) (b₁ : FilMat k X₂ Y₁) (c₁ : FilMat k X₁ Y₂) (d₁ : FilMat k X₂ Y₂)
    (a₂ : FilMat k X₁ Y₁) (b₂ : FilMat k X₂ Y₁) (c₂ : FilMat k X₁ Y₂) (d₂ : FilMat k X₂ Y₂) :
    FilMat.add (blockMat a₁ b₁ c₁ d₁) (blockMat a₂ b₂ c₂ d₂) =
      blockMat (FilMat.add a₁ a₂) (FilMat.add b₁ b₂) (FilMat.add c₁ c₂) (FilMat.add d₁ d₂) := by
  apply filMat_biprod_ext_right
  · apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_fst_inl, filMat_add_comp, filMat_comp_add,
          blockMat_fst_inl, blockMat_fst_inl]
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_fst_inr, filMat_add_comp, filMat_comp_add,
          blockMat_fst_inr, blockMat_fst_inr]
  · apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_snd_inl, filMat_add_comp, filMat_comp_add,
          blockMat_snd_inl, blockMat_snd_inl]
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_snd_inr, filMat_add_comp, filMat_comp_add,
          blockMat_snd_inr, blockMat_snd_inr]

lemma blockMat_neg {k : CRing} {X₁ X₂ Y₁ Y₂ : List Int}
    (a : FilMat k X₁ Y₁) (b : FilMat k X₂ Y₁) (c : FilMat k X₁ Y₂) (d : FilMat k X₂ Y₂) :
    FilMat.neg (blockMat a b c d) =
      blockMat (FilMat.neg a) (FilMat.neg b) (FilMat.neg c) (FilMat.neg d) := by
  apply filMat_biprod_ext_right
  · apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_fst_inl, filMat_neg_comp, filMat_comp_neg,
          blockMat_fst_inl]
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_fst_inr, filMat_neg_comp, filMat_comp_neg,
          blockMat_fst_inr]
  · apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_snd_inl, filMat_neg_comp, filMat_comp_neg,
          blockMat_snd_inl]
    · rw [filMat_comp_assoc, filMat_comp_assoc, blockMat_snd_inr, filMat_neg_comp, filMat_comp_neg,
          blockMat_snd_inr]

lemma blockMat_id {k : CRing} (X₁ X₂ : List Int) :
    blockMat (FilMat.id k X₁) (FilMat.zero k X₂ X₁) (FilMat.zero k X₁ X₂) (FilMat.id k X₂) =
      FilMat.id k (X₁ ++ X₂) := by
  unfold blockMat
  simp only [filMat_id_comp, filMat_zero_comp, filMat_comp_zero, filMat_add_zero, filMat_zero_add,
             filMat_biprod_id]

lemma blockMat_zero {k : CRing} (X₁ X₂ Y₁ Y₂ : List Int) :
    blockMat (FilMat.zero k X₁ Y₁) (FilMat.zero k X₂ Y₁) (FilMat.zero k X₁ Y₂) (FilMat.zero k X₂ Y₂) =
      FilMat.zero k (X₁ ++ X₂) (Y₁ ++ Y₂) := by
  unfold blockMat
  simp only [filMat_zero_comp, filMat_comp_zero, filMat_add_zero]

-- Boundedly filtered 1-periodic chain complexes over k

structure FilCpx (k : CRing) where
  deg : List Int
  diff : FilMat k deg deg
  diff_sq : FilMat.comp diff diff = FilMat.zero k deg deg

structure FilChainMap {k : CRing} (X Y : FilCpx k) where
  toMat : FilMat k X.deg Y.deg
  comm : FilMat.comp Y.diff toMat = FilMat.comp toMat X.diff

lemma filChainMap_ext {k : CRing} {X Y : FilCpx k} {f g : FilChainMap X Y}
    (h : f.toMat = g.toMat) : f = g := by
  cases f; cases g; cases h; rfl

def FilChainMap.id {k : CRing} (X : FilCpx k) : FilChainMap X X where
  toMat := FilMat.id k X.deg
  comm := by rw [filMat_comp_id, filMat_id_comp]

def FilChainMap.comp {k : CRing} {X Y Z : FilCpx k}
    (g : FilChainMap Y Z) (f : FilChainMap X Y) : FilChainMap X Z where
  toMat := FilMat.comp g.toMat f.toMat
  comm := by rw [← filMat_comp_assoc, g.comm, filMat_comp_assoc, f.comm, ← filMat_comp_assoc]

def FilChainMap.zero {k : CRing} (X Y : FilCpx k) : FilChainMap X Y where
  toMat := FilMat.zero k X.deg Y.deg
  comm := by rw [filMat_comp_zero, filMat_zero_comp]

def FilChainMap.add {k : CRing} {X Y : FilCpx k}
    (f g : FilChainMap X Y) : FilChainMap X Y where
  toMat := FilMat.add f.toMat g.toMat
  comm := by rw [filMat_comp_add, filMat_add_comp, f.comm, g.comm]

def FilChainMap.neg {k : CRing} {X Y : FilCpx k}
    (f : FilChainMap X Y) : FilChainMap X Y where
  toMat := FilMat.neg f.toMat
  comm := by rw [filMat_comp_neg, filMat_neg_comp, f.comm]

def ChainHomotopy {k : CRing} {X Y : FilCpx k} (f g : FilChainMap X Y) : Prop :=
  ∃ h : FilMat k X.deg Y.deg,
    FilMat.add f.toMat (FilMat.neg g.toMat) =
      FilMat.add (FilMat.comp Y.diff h) (FilMat.comp h X.diff)

lemma chainHomotopy_refl {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) :
    ChainHomotopy f f :=
  ⟨FilMat.zero k X.deg Y.deg, by
    rw [filMat_add_right_neg, filMat_comp_zero, filMat_zero_comp, filMat_zero_add]⟩

lemma chainHomotopy_symm {k : CRing} {X Y : FilCpx k} {f g : FilChainMap X Y}
    (h : ChainHomotopy f g) : ChainHomotopy g f := by
  obtain ⟨s, hs⟩ := h
  refine ⟨FilMat.neg s, ?_⟩
  have h1 := congrArg FilMat.neg hs
  rw [filMat_neg_add, filMat_neg_neg, filMat_add_comm, filMat_neg_add,
      ← filMat_comp_neg, ← filMat_neg_comp] at h1
  exact h1

lemma chainHomotopy_trans {k : CRing} {X Y : FilCpx k} {f g e : FilChainMap X Y}
    (h₁ : ChainHomotopy f g) (h₂ : ChainHomotopy g e) : ChainHomotopy f e := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  refine ⟨FilMat.add s₁ s₂, ?_⟩
  have hsum : FilMat.add (FilMat.add f.toMat (FilMat.neg g.toMat))
                         (FilMat.add g.toMat (FilMat.neg e.toMat)) =
      FilMat.add f.toMat (FilMat.neg e.toMat) := by
    rw [filMat_add_assoc, ← filMat_add_assoc (FilMat.neg g.toMat),
        filMat_add_left_neg, filMat_zero_add]
  rw [← hsum, hs₁, hs₂, filMat_comp_add, filMat_add_comp]
  rw [filMat_add_assoc, ← filMat_add_assoc (FilMat.comp s₁ X.diff),
      filMat_add_comm (FilMat.comp s₁ X.diff), filMat_add_assoc (FilMat.comp Y.diff s₂),
      ← filMat_add_assoc]

lemma chainHomotopy_comp_left {k : CRing} {X Y Z : FilCpx k}
    (g : FilChainMap Y Z) {f₁ f₂ : FilChainMap X Y} (h : ChainHomotopy f₁ f₂) :
    ChainHomotopy (FilChainMap.comp g f₁) (FilChainMap.comp g f₂) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨FilMat.comp g.toMat s, ?_⟩
  change FilMat.add (FilMat.comp g.toMat f₁.toMat) (FilMat.neg (FilMat.comp g.toMat f₂.toMat)) = _
  rw [← filMat_comp_neg, ← filMat_comp_add, hs, filMat_comp_add,
      ← filMat_comp_assoc, ← g.comm, filMat_comp_assoc, filMat_comp_assoc]

lemma chainHomotopy_comp_right {k : CRing} {X Y Z : FilCpx k}
    {g₁ g₂ : FilChainMap Y Z} (f : FilChainMap X Y) (h : ChainHomotopy g₁ g₂) :
    ChainHomotopy (FilChainMap.comp g₁ f) (FilChainMap.comp g₂ f) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨FilMat.comp s f.toMat, ?_⟩
  change FilMat.add (FilMat.comp g₁.toMat f.toMat) (FilMat.neg (FilMat.comp g₂.toMat f.toMat)) = _
  rw [← filMat_neg_comp, ← filMat_add_comp, hs, filMat_add_comp,
      filMat_comp_assoc, filMat_comp_assoc, f.comm]
  rw [filMat_comp_assoc]

lemma chainHomotopy_add {k : CRing} {X Y : FilCpx k}
    {f₁ f₂ g₁ g₂ : FilChainMap X Y}
    (hf : ChainHomotopy f₁ f₂) (hg : ChainHomotopy g₁ g₂) :
    ChainHomotopy (FilChainMap.add f₁ g₁) (FilChainMap.add f₂ g₂) := by
  obtain ⟨s₁, hs₁⟩ := hf
  obtain ⟨s₂, hs₂⟩ := hg
  refine ⟨FilMat.add s₁ s₂, ?_⟩
  change FilMat.add (FilMat.add f₁.toMat g₁.toMat) (FilMat.neg (FilMat.add f₂.toMat g₂.toMat)) = _
  rw [filMat_neg_add, filMat_add_assoc, ← filMat_add_assoc g₁.toMat,
      filMat_add_comm g₁.toMat (FilMat.neg f₂.toMat), filMat_add_assoc (FilMat.neg f₂.toMat),
      ← filMat_add_assoc f₁.toMat, hs₁, hs₂, filMat_comp_add, filMat_add_comp,
      filMat_add_assoc, ← filMat_add_assoc (FilMat.comp s₁ X.diff),
      filMat_add_comm (FilMat.comp s₁ X.diff), filMat_add_assoc (FilMat.comp Y.diff s₂),
      ← filMat_add_assoc]

lemma chainHomotopy_neg {k : CRing} {X Y : FilCpx k}
    {f g : FilChainMap X Y} (h : ChainHomotopy f g) :
    ChainHomotopy (FilChainMap.neg f) (FilChainMap.neg g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨FilMat.neg s, ?_⟩
  change FilMat.add (FilMat.neg f.toMat) (FilMat.neg (FilMat.neg g.toMat)) = _
  have h1 := congrArg FilMat.neg hs
  rw [filMat_neg_add, filMat_neg_add, ← filMat_comp_neg, ← filMat_neg_comp] at h1
  exact h1

def FilHom {k : CRing} (X Y : FilCpx k) : Type :=
  Quot (@ChainHomotopy k X Y)

def FilHom.mk {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) : FilHom X Y :=
  Quot.mk _ f

lemma filHom_sound {k : CRing} {X Y : FilCpx k} {f g : FilChainMap X Y}
    (h : ChainHomotopy f g) : FilHom.mk f = FilHom.mk g :=
  Quot.sound h

lemma filHom_exact {k : CRing} {X Y : FilCpx k} {f g : FilChainMap X Y}
    (h : FilHom.mk f = FilHom.mk g) : ChainHomotopy f g := by
  have heqv : Equivalence (@ChainHomotopy k X Y) :=
    ⟨@chainHomotopy_refl k X Y, @chainHomotopy_symm k X Y, @chainHomotopy_trans k X Y⟩
  exact Quotient.exact (s := ⟨@ChainHomotopy k X Y, heqv⟩) h

def FilHom.comp {k : CRing} {X Y Z : FilCpx k} :
    FilHom Y Z → FilHom X Y → FilHom X Z :=
  Quot.lift₂ (fun g f => FilHom.mk (FilChainMap.comp g f))
    (fun g _ _ h => filHom_sound (chainHomotopy_comp_left g h))
    (fun _ _ f h => filHom_sound (chainHomotopy_comp_right f h))

def FilHom.add {k : CRing} {X Y : FilCpx k} :
    FilHom X Y → FilHom X Y → FilHom X Y :=
  Quot.lift₂ (fun f g => FilHom.mk (FilChainMap.add f g))
    (fun f _ _ h => filHom_sound (chainHomotopy_add (chainHomotopy_refl f) h))
    (fun _ _ g h => filHom_sound (chainHomotopy_add h (chainHomotopy_refl g)))

def FilHom.neg {k : CRing} {X Y : FilCpx k} :
    FilHom X Y → FilHom X Y :=
  Quot.lift (fun f => FilHom.mk (FilChainMap.neg f))
    (fun _ _ h => filHom_sound (chainHomotopy_neg h))

def FilCpx.zeroObj (k : CRing) : FilCpx k where
  deg := []
  diff := FilMat.zero k [] []
  diff_sq := filMat_ext fun i _ => Fin.elim0 i

abbrev FilCpx.biprod {k : CRing} (X Y : FilCpx k) : FilCpx k where
  deg := X.deg ++ Y.deg
  diff := blockMat X.diff (FilMat.zero k Y.deg X.deg) (FilMat.zero k X.deg Y.deg) Y.diff
  diff_sq := by
    rw [blockMat_comp, X.diff_sq, Y.diff_sq]
    simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, blockMat_zero]

def FilChainMap.inl {k : CRing} (X Y : FilCpx k) : FilChainMap X (FilCpx.biprod X Y) where
  toMat := FilMat.inl k X.deg Y.deg
  comm := by
    apply filMat_biprod_ext_right
    · rw [blockMat_fst_inl, ← filMat_comp_assoc, filMat_fst_inl, filMat_id_comp]
    · rw [blockMat_snd_inl, ← filMat_comp_assoc, filMat_snd_inl, filMat_zero_comp]

def FilChainMap.inr {k : CRing} (X Y : FilCpx k) : FilChainMap Y (FilCpx.biprod X Y) where
  toMat := FilMat.inr k X.deg Y.deg
  comm := by
    apply filMat_biprod_ext_right
    · rw [blockMat_fst_inr, ← filMat_comp_assoc, filMat_fst_inr, filMat_zero_comp]
    · rw [blockMat_snd_inr, ← filMat_comp_assoc, filMat_snd_inr, filMat_id_comp]

def FilChainMap.fst {k : CRing} (X Y : FilCpx k) : FilChainMap (FilCpx.biprod X Y) X where
  toMat := FilMat.fst k X.deg Y.deg
  comm := by
    apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_fst_inl, filMat_comp_id, filMat_comp_assoc, blockMat_fst_inl]
    · rw [filMat_comp_assoc, filMat_fst_inr, filMat_comp_zero, filMat_comp_assoc, blockMat_fst_inr]

def FilChainMap.snd {k : CRing} (X Y : FilCpx k) : FilChainMap (FilCpx.biprod X Y) Y where
  toMat := FilMat.snd k X.deg Y.deg
  comm := by
    apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_snd_inl, filMat_comp_zero, filMat_comp_assoc, blockMat_snd_inl]
    · rw [filMat_comp_assoc, filMat_snd_inr, filMat_comp_id, filMat_comp_assoc, blockMat_snd_inr]

abbrev filAddCat (k : CRing) : AdditiveCat where
  Obj := FilCpx k
  Hom := FilHom
  id X := FilHom.mk (FilChainMap.id X)
  comp := FilHom.comp
  id_comp f := by
    induction f using Quot.ind with
    | _ f => exact congrArg FilHom.mk (filChainMap_ext (filMat_id_comp f.toMat))
  comp_id f := by
    induction f using Quot.ind with
    | _ f => exact congrArg FilHom.mk (filChainMap_ext (filMat_comp_id f.toMat))
  comp_assoc h g f := by
    induction h using Quot.ind with | _ h =>
    induction g using Quot.ind with | _ g =>
    induction f using Quot.ind with | _ f =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_comp_assoc h.toMat g.toMat f.toMat))
  zero := FilHom.mk (FilChainMap.zero _ _)
  add := FilHom.add
  neg := FilHom.neg
  add_assoc f g h := by
    induction f using Quot.ind with | _ f =>
    induction g using Quot.ind with | _ g =>
    induction h using Quot.ind with | _ h =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_add_assoc f.toMat g.toMat h.toMat))
  zero_add f := by
    induction f using Quot.ind with | _ f =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_zero_add f.toMat))
  add_left_neg f := by
    induction f using Quot.ind with | _ f =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_add_left_neg f.toMat))
  add_comm f g := by
    induction f using Quot.ind with | _ f =>
    induction g using Quot.ind with | _ g =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_add_comm f.toMat g.toMat))
  comp_add h f g := by
    induction h using Quot.ind with | _ h =>
    induction f using Quot.ind with | _ f =>
    induction g using Quot.ind with | _ g =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_comp_add h.toMat f.toMat g.toMat))
  add_comp g h f := by
    induction g using Quot.ind with | _ g =>
    induction h using Quot.ind with | _ h =>
    induction f using Quot.ind with | _ f =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_add_comp g.toMat h.toMat f.toMat))
  comp_zero h := by
    induction h using Quot.ind with | _ h =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_comp_zero h.toMat))
  zero_comp f := by
    induction f using Quot.ind with | _ f =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_zero_comp f.toMat))
  zeroObj := FilCpx.zeroObj k
  zeroObj_to X f := by
    induction f using Quot.ind with | _ f =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_ext fun i _ => Fin.elim0 i))
  zeroObj_from X g := by
    induction g using Quot.ind with | _ g =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_ext fun _ j => Fin.elim0 j))
  biprod := FilCpx.biprod
  inl X Y := FilHom.mk (FilChainMap.inl X Y)
  inr X Y := FilHom.mk (FilChainMap.inr X Y)
  fst X Y := FilHom.mk (FilChainMap.fst X Y)
  snd X Y := FilHom.mk (FilChainMap.snd X Y)
  fst_inl X Y := congrArg FilHom.mk (filChainMap_ext (filMat_fst_inl k X.deg Y.deg))
  fst_inr X Y := congrArg FilHom.mk (filChainMap_ext (filMat_fst_inr k X.deg Y.deg))
  snd_inl X Y := congrArg FilHom.mk (filChainMap_ext (filMat_snd_inl k X.deg Y.deg))
  snd_inr X Y := congrArg FilHom.mk (filChainMap_ext (filMat_snd_inr k X.deg Y.deg))
  biprod_id X Y := congrArg FilHom.mk (filChainMap_ext (filMat_biprod_id k X.deg Y.deg))


-- ============================================================================
-- Section 3: Triangulated Structure on FilCpx k (TR1, TR2, TR3, TR4)
-- ============================================================================

-- Extra helpers for colMat / rowMat

lemma colMat_fst {k : CRing} {X Y₁ Y₂ : List Int}
    (a : FilMat k X Y₁) (b : FilMat k X Y₂) :
    FilMat.comp (FilMat.fst k Y₁ Y₂) (colMat a b) = a := by
  unfold colMat
  rw [filMat_comp_add, ← filMat_comp_assoc, ← filMat_comp_assoc,
      filMat_fst_inl, filMat_fst_inr, filMat_id_comp, filMat_zero_comp, filMat_add_zero]

lemma colMat_snd {k : CRing} {X Y₁ Y₂ : List Int}
    (a : FilMat k X Y₁) (b : FilMat k X Y₂) :
    FilMat.comp (FilMat.snd k Y₁ Y₂) (colMat a b) = b := by
  unfold colMat
  rw [filMat_comp_add, ← filMat_comp_assoc, ← filMat_comp_assoc,
      filMat_snd_inl, filMat_snd_inr, filMat_zero_comp, filMat_id_comp, filMat_zero_add]

lemma rowMat_inl {k : CRing} {X₁ X₂ Y : List Int}
    (a : FilMat k X₁ Y) (b : FilMat k X₂ Y) :
    FilMat.comp (rowMat a b) (FilMat.inl k X₁ X₂) = a := by
  unfold rowMat
  rw [filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc,
      filMat_fst_inl, filMat_snd_inl, filMat_comp_id, filMat_comp_zero, filMat_add_zero]

lemma rowMat_inr {k : CRing} {X₁ X₂ Y : List Int}
    (a : FilMat k X₁ Y) (b : FilMat k X₂ Y) :
    FilMat.comp (rowMat a b) (FilMat.inr k X₁ X₂) = b := by
  unfold rowMat
  rw [filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc,
      filMat_fst_inr, filMat_snd_inr, filMat_comp_zero, filMat_comp_id, filMat_zero_add]

lemma rowMat_comp_colMat {k : CRing} {X Y₁ Y₂ Z : List Int}
    (a : FilMat k Y₁ Z) (b : FilMat k Y₂ Z) (c : FilMat k X Y₁) (d : FilMat k X Y₂) :
    FilMat.comp (rowMat a b) (colMat c d) =
      FilMat.add (FilMat.comp a c) (FilMat.comp b d) := by
  unfold rowMat colMat
  simp only [filMat_add_comp, filMat_comp_add, filMat_comp_assoc]
  rw [← filMat_comp_assoc (FilMat.fst k Y₁ Y₂), filMat_fst_inl, filMat_id_comp,
      ← filMat_comp_assoc (FilMat.fst k Y₁ Y₂), filMat_fst_inr, filMat_zero_comp,
      filMat_comp_zero,
      ← filMat_comp_assoc (FilMat.snd k Y₁ Y₂), filMat_snd_inl, filMat_zero_comp,
      filMat_comp_zero, filMat_add_zero, filMat_zero_add,
      ← filMat_comp_assoc (FilMat.snd k Y₁ Y₂), filMat_snd_inr, filMat_id_comp]

lemma colMat_comp_rowMat {k : CRing} {X₁ X₂ Y Z₁ Z₂ : List Int}
    (a : FilMat k Y Z₁) (b : FilMat k Y Z₂) (c : FilMat k X₁ Y) (d : FilMat k X₂ Y) :
    FilMat.comp (colMat a b) (rowMat c d) =
      blockMat (FilMat.comp a c) (FilMat.comp a d) (FilMat.comp b c) (FilMat.comp b d) := by
  apply filMat_biprod_ext_right
  · apply filMat_biprod_ext_left
    · simp only [filMat_comp_assoc]; rw [blockMat_fst_inl, ← filMat_comp_assoc, colMat_fst, rowMat_inl]
    · simp only [filMat_comp_assoc]; rw [blockMat_fst_inr, ← filMat_comp_assoc, colMat_fst, rowMat_inr]
  · apply filMat_biprod_ext_left
    · simp only [filMat_comp_assoc]; rw [blockMat_snd_inl, ← filMat_comp_assoc, colMat_snd, rowMat_inl]
    · simp only [filMat_comp_assoc]; rw [blockMat_snd_inr, ← filMat_comp_assoc, colMat_snd, rowMat_inr]

lemma rowMat_comp_blockMat {k : CRing} {X₁ X₂ Y₁ Y₂ Z : List Int}
    (r₁ : FilMat k Y₁ Z) (r₂ : FilMat k Y₂ Z)
    (a : FilMat k X₁ Y₁) (b : FilMat k X₂ Y₁) (c : FilMat k X₁ Y₂) (d : FilMat k X₂ Y₂) :
    FilMat.comp (rowMat r₁ r₂) (blockMat a b c d) =
      rowMat (FilMat.add (FilMat.comp r₁ a) (FilMat.comp r₂ c))
             (FilMat.add (FilMat.comp r₁ b) (FilMat.comp r₂ d)) := by
  apply filMat_biprod_ext_left
  · rw [rowMat_inl, filMat_comp_assoc]
    unfold rowMat
    rw [filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc, blockMat_fst_inl, blockMat_snd_inl]
  · rw [rowMat_inr, filMat_comp_assoc]
    unfold rowMat
    rw [filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc, blockMat_fst_inr, blockMat_snd_inr]

lemma blockMat_comp_colMat {k : CRing} {X Y₁ Y₂ Z₁ Z₂ : List Int}
    (a : FilMat k Y₁ Z₁) (b : FilMat k Y₂ Z₁) (c : FilMat k Y₁ Z₂) (d : FilMat k Y₂ Z₂)
    (c₁ : FilMat k X Y₁) (c₂ : FilMat k X Y₂) :
    FilMat.comp (blockMat a b c d) (colMat c₁ c₂) =
      colMat (FilMat.add (FilMat.comp a c₁) (FilMat.comp b c₂))
             (FilMat.add (FilMat.comp c c₁) (FilMat.comp d c₂)) := by
  apply filMat_biprod_ext_right
  · rw [colMat_fst, ← filMat_comp_assoc]
    unfold colMat
    rw [filMat_comp_add, ← filMat_comp_assoc, ← filMat_comp_assoc,
        filMat_comp_assoc (FilMat.fst k Z₁ Z₂), blockMat_fst_inl,
        filMat_comp_assoc (FilMat.fst k Z₁ Z₂), blockMat_fst_inr]
  · rw [colMat_snd, ← filMat_comp_assoc]
    unfold colMat
    rw [filMat_comp_add, ← filMat_comp_assoc, ← filMat_comp_assoc,
        filMat_comp_assoc (FilMat.snd k Z₁ Z₂), blockMat_snd_inl,
        filMat_comp_assoc (FilMat.snd k Z₁ Z₂), blockMat_snd_inr]

lemma comp_rowMat {k : CRing} {X₁ X₂ Y Z : List Int}
    (f : FilMat k Y Z) (a : FilMat k X₁ Y) (b : FilMat k X₂ Y) :
    FilMat.comp f (rowMat a b) = rowMat (FilMat.comp f a) (FilMat.comp f b) := by
  apply filMat_biprod_ext_left
  · rw [filMat_comp_assoc, rowMat_inl, rowMat_inl]
  · rw [filMat_comp_assoc, rowMat_inr, rowMat_inr]

lemma colMat_comp {k : CRing} {W X Y₁ Y₂ : List Int}
    (a : FilMat k X Y₁) (b : FilMat k X Y₂) (f : FilMat k W X) :
    FilMat.comp (colMat a b) f = colMat (FilMat.comp a f) (FilMat.comp b f) := by
  apply filMat_biprod_ext_right
  · rw [← filMat_comp_assoc, colMat_fst, colMat_fst]
  · rw [← filMat_comp_assoc, colMat_snd, colMat_snd]

lemma rowMat_add {k : CRing} {X₁ X₂ Y : List Int}
    (a₁ : FilMat k X₁ Y) (b₁ : FilMat k X₂ Y) (a₂ : FilMat k X₁ Y) (b₂ : FilMat k X₂ Y) :
    FilMat.add (rowMat a₁ b₁) (rowMat a₂ b₂) = rowMat (FilMat.add a₁ a₂) (FilMat.add b₁ b₂) := by
  apply filMat_biprod_ext_left
  · rw [filMat_add_comp, rowMat_inl, rowMat_inl, rowMat_inl]
  · rw [filMat_add_comp, rowMat_inr, rowMat_inr, rowMat_inr]

lemma rowMat_neg {k : CRing} {X₁ X₂ Y : List Int}
    (a : FilMat k X₁ Y) (b : FilMat k X₂ Y) :
    FilMat.neg (rowMat a b) = rowMat (FilMat.neg a) (FilMat.neg b) := by
  apply filMat_biprod_ext_left
  · rw [filMat_neg_comp, rowMat_inl, rowMat_inl]
  · rw [filMat_neg_comp, rowMat_inr, rowMat_inr]

-- Shift functor Sigma(deg, d) = (deg, -d)

abbrev FilCpx.shift {k : CRing} (X : FilCpx k) : FilCpx k where
  deg := X.deg
  diff := FilMat.neg X.diff
  diff_sq := by rw [filMat_comp_neg, filMat_neg_comp, filMat_neg_neg, X.diff_sq]

lemma filCpx_shift_shift {k : CRing} (X : FilCpx k) : X.shift.shift = X := by
  cases X with
  | mk deg diff hsq =>
    dsimp only [FilCpx.shift]
    congr 1
    exact filMat_neg_neg diff

def FilChainMap.shift {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) :
    FilChainMap X.shift Y.shift where
  toMat := f.toMat
  comm := by
    change FilMat.comp (FilMat.neg Y.diff) f.toMat = FilMat.comp f.toMat (FilMat.neg X.diff)
    rw [filMat_neg_comp, filMat_comp_neg, f.comm]

lemma chainHomotopy_shift {k : CRing} {X Y : FilCpx k} {f g : FilChainMap X Y}
    (h : ChainHomotopy f g) : ChainHomotopy f.shift g.shift := by
  obtain ⟨s, hs⟩ := h
  refine ⟨FilMat.neg s, ?_⟩
  change FilMat.add f.toMat (FilMat.neg g.toMat) =
    FilMat.add (FilMat.comp (FilMat.neg Y.diff) (FilMat.neg s))
               (FilMat.comp (FilMat.neg s) (FilMat.neg X.diff))
  rw [filMat_comp_neg, filMat_neg_comp, filMat_neg_neg,
      filMat_comp_neg, filMat_neg_comp, filMat_neg_neg]
  exact hs

def FilHom.shift {k : CRing} {X Y : FilCpx k} : FilHom X Y → FilHom X.shift Y.shift :=
  Quot.lift (fun f => FilHom.mk f.shift)
    (fun _ _ h => filHom_sound (chainHomotopy_shift h))

abbrev filShiftFunctor (k : CRing) : AdditiveFunctor (filAddCat k) (filAddCat k) where
  obj := FilCpx.shift
  map := FilHom.shift
  map_id X := rfl
  map_comp g f := by
    induction g using Quot.ind with | _ g =>
    induction f using Quot.ind with | _ f => rfl
  map_add f g := by
    induction f using Quot.ind with | _ f =>
    induction g using Quot.ind with | _ g => rfl
  map_zero := rfl

def filShiftShiftIso (k : CRing) (X : FilCpx k) :
    CatIso (filAddCat k) X X.shift.shift where
  hom := FilHom.mk ⟨FilMat.id k X.deg, by
    change FilMat.comp (FilMat.neg (FilMat.neg X.diff)) (FilMat.id k X.deg) =
      FilMat.comp (FilMat.id k X.deg) X.diff
    rw [filMat_neg_neg, filMat_comp_id, filMat_id_comp]⟩
  inv := FilHom.mk ⟨FilMat.id k X.deg, by
    change FilMat.comp X.diff (FilMat.id k X.deg) =
      FilMat.comp (FilMat.id k X.deg) (FilMat.neg (FilMat.neg X.diff))
    rw [filMat_neg_neg, filMat_comp_id, filMat_id_comp]⟩
  hom_inv := congrArg FilHom.mk (filChainMap_ext (filMat_id_comp _))
  inv_hom := congrArg FilHom.mk (filChainMap_ext (filMat_id_comp _))

abbrev filShiftAuto (k : CRing) : AddAutoEquiv (filAddCat k) where
  F := filShiftFunctor k
  inv := filShiftFunctor k
  unit :=
    { toTrans :=
        { app := fun X => (filShiftShiftIso k X).hom
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f => exact congrArg FilHom.mk (filChainMap_ext (by
                change FilMat.comp f.toMat (FilMat.id k _) = FilMat.comp (FilMat.id k _) f.toMat
                rw [filMat_comp_id, filMat_id_comp])) }
      invTrans :=
        { app := fun X => (filShiftShiftIso k X).inv
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f => exact congrArg FilHom.mk (filChainMap_ext (by
                change FilMat.comp f.toMat (FilMat.id k _) = FilMat.comp (FilMat.id k _) f.toMat
                rw [filMat_comp_id, filMat_id_comp])) }
      hom_inv := fun X => (filShiftShiftIso k X).hom_inv
      inv_hom := fun X => (filShiftShiftIso k X).inv_hom }
  counit :=
    { toTrans :=
        { app := fun X => (filShiftShiftIso k X).inv
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f => exact congrArg FilHom.mk (filChainMap_ext (by
                change FilMat.comp f.toMat (FilMat.id k _) = FilMat.comp (FilMat.id k _) f.toMat
                rw [filMat_comp_id, filMat_id_comp])) }
      invTrans :=
        { app := fun X => (filShiftShiftIso k X).hom
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f => exact congrArg FilHom.mk (filChainMap_ext (by
                change FilMat.comp f.toMat (FilMat.id k _) = FilMat.comp (FilMat.id k _) f.toMat
                rw [filMat_comp_id, filMat_id_comp])) }
      hom_inv := fun X => (filShiftShiftIso k X).inv_hom
      inv_hom := fun X => (filShiftShiftIso k X).hom_inv }

-- Standard mapping cone and distinguished triangles

abbrev stdCone {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) : FilCpx k where
  deg := X.deg ++ Y.deg
  diff := blockMat (FilMat.neg X.diff) (FilMat.zero k Y.deg X.deg) f.toMat Y.diff
  diff_sq := by
    rw [blockMat_comp]
    have h11 : FilMat.add (FilMat.comp (FilMat.neg X.diff) (FilMat.neg X.diff))
        (FilMat.comp (FilMat.zero k Y.deg X.deg) f.toMat) = FilMat.zero k X.deg X.deg := by
      rw [filMat_comp_neg, filMat_neg_comp, filMat_neg_neg, X.diff_sq,
          filMat_zero_comp, filMat_add_zero]
    have h12 : FilMat.add (FilMat.comp (FilMat.neg X.diff) (FilMat.zero k Y.deg X.deg))
        (FilMat.comp (FilMat.zero k Y.deg X.deg) Y.diff) = FilMat.zero k Y.deg X.deg := by
      rw [filMat_comp_zero, filMat_zero_comp, filMat_zero_add]
    have h21 : FilMat.add (FilMat.comp f.toMat (FilMat.neg X.diff))
        (FilMat.comp Y.diff f.toMat) = FilMat.zero k X.deg Y.deg := by
      rw [filMat_comp_neg, ← f.comm, filMat_add_left_neg]
    have h22 : FilMat.add (FilMat.comp f.toMat (FilMat.zero k Y.deg X.deg))
        (FilMat.comp Y.diff Y.diff) = FilMat.zero k Y.deg Y.deg := by
      rw [filMat_comp_zero, Y.diff_sq, filMat_zero_add]
    rw [h11, h12, h21, h22, blockMat_zero]

def stdConeIn {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) :
    FilChainMap Y (stdCone f) where
  toMat := FilMat.inr k X.deg Y.deg
  comm := by
    apply filMat_biprod_ext_right
    · rw [blockMat_fst_inr, ← filMat_comp_assoc, filMat_fst_inr, filMat_zero_comp]
    · rw [blockMat_snd_inr, ← filMat_comp_assoc, filMat_snd_inr, filMat_id_comp]

def stdConeOut {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) :
    FilChainMap (stdCone f) X.shift where
  toMat := FilMat.fst k X.deg Y.deg
  comm := by
    apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_fst_inl, filMat_comp_id, filMat_comp_assoc, blockMat_fst_inl]
    · rw [filMat_comp_assoc, filMat_fst_inr, filMat_comp_zero, filMat_comp_assoc, blockMat_fst_inr]

abbrev stdTriangle {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) :
    Triangle (filAddCat k) (filShiftAuto k).F where
  X := X
  Y := Y
  Z := stdCone f
  f := FilHom.mk f
  g := FilHom.mk (stdConeIn f)
  h := FilHom.mk (stdConeOut f)

def FilDistinguished (k : CRing) (T : Triangle (filAddCat k) (filShiftAuto k).F) : Prop :=
  ∃ (X Y : FilCpx k) (f : FilChainMap X Y), Nonempty (TriangleIso (stdTriangle f) T)

-- TriangleIso utilities

def triangleIso_refl {C : AdditiveCat} {S : AdditiveFunctor C C}
    (T : Triangle C S) : TriangleIso T T where
  isoX := catIso_refl C T.X
  isoY := catIso_refl C T.Y
  isoZ := catIso_refl C T.Z
  comm := ⟨by dsimp only [catIso_refl]; rw [C.id_comp, C.comp_id],
           by dsimp only [catIso_refl]; rw [C.id_comp, C.comp_id],
           by dsimp only [catIso_refl]; rw [S.map_id, C.id_comp, C.comp_id]⟩

def triangleIso_symm {C : AdditiveCat} {S : AdditiveFunctor C C}
    {T₁ T₂ : Triangle C S} (e : TriangleIso T₁ T₂) : TriangleIso T₂ T₁ where
  isoX := catIso_symm e.isoX
  isoY := catIso_symm e.isoY
  isoZ := catIso_symm e.isoZ
  comm := by
    rcases e.comm with ⟨h1, h2, h3⟩
    dsimp only [catIso_symm]
    refine ⟨?_, ?_, ?_⟩
    · calc C.comp e.isoY.inv T₂.f
          = C.comp (C.comp e.isoY.inv T₂.f) (C.comp e.isoX.hom e.isoX.inv) := by
              rw [e.isoX.hom_inv, C.comp_id]
        _ = C.comp (C.comp e.isoY.inv (C.comp T₂.f e.isoX.hom)) e.isoX.inv := by
              rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc T₂.f]
        _ = C.comp (C.comp e.isoY.inv (C.comp e.isoY.hom T₁.f)) e.isoX.inv := by rw [← h1]
        _ = C.comp T₁.f e.isoX.inv := by rw [← C.comp_assoc, e.isoY.inv_hom, C.id_comp]
    · calc C.comp e.isoZ.inv T₂.g
          = C.comp (C.comp e.isoZ.inv T₂.g) (C.comp e.isoY.hom e.isoY.inv) := by
              rw [e.isoY.hom_inv, C.comp_id]
        _ = C.comp (C.comp e.isoZ.inv (C.comp T₂.g e.isoY.hom)) e.isoY.inv := by
              rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc T₂.g]
        _ = C.comp (C.comp e.isoZ.inv (C.comp e.isoZ.hom T₁.g)) e.isoY.inv := by rw [← h2]
        _ = C.comp T₁.g e.isoY.inv := by rw [← C.comp_assoc, e.isoZ.inv_hom, C.id_comp]
    · have hSinv : C.comp (S.map e.isoX.inv) (S.map e.isoX.hom) = C.id (S.obj T₁.X) := by
        rw [← S.map_comp, e.isoX.inv_hom, S.map_id]
      calc C.comp (S.map e.isoX.inv) T₂.h
          = C.comp (C.comp (S.map e.isoX.inv) T₂.h) (C.comp e.isoZ.hom e.isoZ.inv) := by
              rw [e.isoZ.hom_inv, C.comp_id]
        _ = C.comp (C.comp (S.map e.isoX.inv) (C.comp T₂.h e.isoZ.hom)) e.isoZ.inv := by
              rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc T₂.h]
        _ = C.comp (C.comp (S.map e.isoX.inv) (C.comp (S.map e.isoX.hom) T₁.h)) e.isoZ.inv := by
              rw [← h3]
        _ = C.comp T₁.h e.isoZ.inv := by rw [← C.comp_assoc, hSinv, C.id_comp]

def triangleIso_trans {C : AdditiveCat} {S : AdditiveFunctor C C}
    {T₁ T₂ T₃ : Triangle C S} (e₁ : TriangleIso T₁ T₂) (e₂ : TriangleIso T₂ T₃) :
    TriangleIso T₁ T₃ where
  isoX := catIso_trans e₁.isoX e₂.isoX
  isoY := catIso_trans e₁.isoY e₂.isoY
  isoZ := catIso_trans e₁.isoZ e₂.isoZ
  comm := by
    rcases e₁.comm with ⟨a1, a2, a3⟩
    rcases e₂.comm with ⟨b1, b2, b3⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [catIso_trans]
      rw [C.comp_assoc, a1, ← C.comp_assoc, b1, C.comp_assoc]
    · dsimp only [catIso_trans]
      rw [C.comp_assoc, a2, ← C.comp_assoc, b2, C.comp_assoc]
    · dsimp only [catIso_trans]
      rw [S.map_comp, C.comp_assoc, a3, ← C.comp_assoc, b3, C.comp_assoc]

def rotTriangleIso {C : AdditiveCat} {S : AdditiveFunctor C C}
    {T₁ T₂ : Triangle C S} (e : TriangleIso T₁ T₂) :
    TriangleIso (rotTriangle T₁) (rotTriangle T₂) where
  isoX := e.isoY
  isoY := e.isoZ
  isoZ :=
    { hom := S.map e.isoX.hom
      inv := S.map e.isoX.inv
      hom_inv := by dsimp only [rotTriangle]; rw [← S.map_comp, e.isoX.hom_inv, S.map_id]
      inv_hom := by dsimp only [rotTriangle]; rw [← S.map_comp, e.isoX.inv_hom, S.map_id] }
  comm := by
    rcases e.comm with ⟨h1, h2, h3⟩
    refine ⟨h2, h3, ?_⟩
    dsimp only [rotTriangle]
    rw [addCat_comp_neg, addCat_neg_comp, ← S.map_comp, ← S.map_comp, h1]

-- TR1: identity triangle is distinguished

lemma fil_tr1_id (k : CRing) (X : FilCpx k) :
    FilDistinguished k ⟨X, X, FilCpx.zeroObj k, FilHom.mk (FilChainMap.id X),
      FilHom.mk (FilChainMap.zero X (FilCpx.zeroObj k)),
      FilHom.mk (FilChainMap.zero (FilCpx.zeroObj k) X.shift)⟩ := by
  refine ⟨X, X, FilChainMap.id X, ⟨{
    isoX := catIso_refl (filAddCat k) X
    isoY := catIso_refl (filAddCat k) X
    isoZ :=
      { hom := FilHom.mk (FilChainMap.zero (stdCone (FilChainMap.id X)) (FilCpx.zeroObj k))
        inv := FilHom.mk (FilChainMap.zero (FilCpx.zeroObj k) (stdCone (FilChainMap.id X)))
        hom_inv := congrArg FilHom.mk (filChainMap_ext (filMat_ext fun i _ => Fin.elim0 i))
        inv_hom := by
          apply filHom_sound
          refine ⟨blockMat (FilMat.zero k X.deg X.deg) (FilMat.neg (FilMat.id k X.deg))
                           (FilMat.zero k X.deg X.deg) (FilMat.zero k X.deg X.deg), ?_⟩
          change FilMat.add (FilMat.comp (FilMat.zero _ _ _) (FilMat.zero _ _ _))
                            (FilMat.neg (FilMat.id k (X.deg ++ X.deg))) =
            FilMat.add (FilMat.comp (stdCone (FilChainMap.id X)).diff _)
                       (FilMat.comp _ (stdCone (FilChainMap.id X)).diff)
          rw [filMat_zero_comp, filMat_zero_add, ← blockMat_id, blockMat_neg,
              blockMat_comp, blockMat_comp, blockMat_add]
          simp only [filMat_comp_zero, filMat_zero_comp, filMat_comp_neg, filMat_neg_comp,
                     filMat_neg_neg, filMat_id_comp, filMat_comp_id,
                     filMat_zero_add, filMat_add_zero, filMat_neg_zero, filMat_add_right_neg]; rfl }
    comm := ⟨by
        change FilHom.comp (FilHom.mk (FilChainMap.id X)) (FilHom.mk (FilChainMap.id X)) =
               FilHom.comp (FilHom.mk (FilChainMap.id X)) (FilHom.mk (FilChainMap.id X))
        rfl,
      by
        change FilHom.mk _ = FilHom.mk _
        exact congrArg FilHom.mk (filChainMap_ext (filMat_ext fun i _ => Fin.elim0 i)),
      by
        apply filHom_sound
        refine ⟨FilMat.snd k X.deg X.deg, ?_⟩
        change FilMat.add (FilMat.comp (FilMat.id k X.deg) (FilMat.fst k X.deg X.deg))
                          (FilMat.neg (FilMat.comp (FilMat.zero _ _ _) (FilMat.zero _ _ _))) =
          FilMat.add (FilMat.comp (FilMat.neg X.diff) (FilMat.snd k X.deg X.deg))
                     (FilMat.comp (FilMat.snd k X.deg X.deg) (stdCone (FilChainMap.id X)).diff)
        rw [filMat_id_comp, filMat_zero_comp, filMat_neg_zero, filMat_add_zero]
        apply filMat_biprod_ext_left
        · rw [filMat_fst_inl, filMat_add_comp, filMat_comp_assoc, filMat_snd_inl, filMat_comp_zero,
              filMat_zero_add, filMat_comp_assoc, blockMat_snd_inl]
          rfl
        · rw [filMat_fst_inr, filMat_add_comp, filMat_comp_assoc, filMat_snd_inr, filMat_comp_id,
              filMat_comp_assoc, blockMat_snd_inr, filMat_add_left_neg]⟩ }⟩⟩

-- TR2: forward rotation on a standard triangle

lemma fil_rot_stdTriangle {k : CRing} {X Y : FilCpx k} (f : FilChainMap X Y) :
    FilDistinguished k (rotTriangle (stdTriangle f)) := by
  refine ⟨Y, stdCone f, stdConeIn f, ⟨?_⟩⟩
  let phi : FilChainMap (stdCone (stdConeIn f)) X.shift :=
    { toMat := rowMat (FilMat.zero k Y.deg X.deg) (FilMat.fst k X.deg Y.deg)
      comm := by
        dsimp only [stdConeIn]
        rw [comp_rowMat, filMat_comp_zero, rowMat_comp_blockMat,
            filMat_zero_comp, filMat_zero_comp, filMat_zero_add, filMat_zero_add,
            filMat_fst_inr]
        congr 1
        exact (stdConeOut f).comm }
  let psi : FilChainMap X.shift (stdCone (stdConeIn f)) :=
    { toMat := colMat (FilMat.neg f.toMat) (FilMat.inl k X.deg Y.deg)
      comm := by
        dsimp only [stdConeIn]
        rw [blockMat_comp_colMat, colMat_comp, filMat_zero_comp, filMat_add_zero,
            filMat_comp_neg, filMat_neg_comp, filMat_neg_neg,
            filMat_comp_neg, filMat_neg_comp, filMat_comp_neg, filMat_neg_neg, f.comm]
        congr 1
        apply filMat_biprod_ext_right
        · rw [filMat_comp_add, filMat_comp_neg, ← filMat_comp_assoc, filMat_fst_inr,
              filMat_zero_comp, filMat_neg_zero, filMat_zero_add,
              blockMat_fst_inl, ← filMat_comp_assoc, filMat_fst_inl, filMat_id_comp]
        · rw [filMat_comp_add, filMat_comp_neg, ← filMat_comp_assoc, filMat_snd_inr,
              filMat_id_comp, blockMat_snd_inl,
              ← filMat_comp_assoc, filMat_snd_inl, filMat_zero_comp, filMat_add_left_neg] }
  refine
    { isoX := catIso_refl (filAddCat k) Y
      isoY := catIso_refl (filAddCat k) (stdCone f)
      isoZ :=
        { hom := FilHom.mk phi
          inv := FilHom.mk psi
          hom_inv := by
            apply congrArg FilHom.mk
            apply filChainMap_ext
            change FilMat.comp phi.toMat psi.toMat = FilMat.id k X.deg
            dsimp only [phi, psi]
            rw [rowMat_comp_colMat, filMat_zero_comp, filMat_zero_add, filMat_fst_inl]
          inv_hom := by
            apply filHom_sound
            refine ⟨blockMat (FilMat.zero k Y.deg Y.deg) (FilMat.neg (FilMat.snd k X.deg Y.deg))
                             (FilMat.zero k Y.deg (X.deg ++ Y.deg))
                             (FilMat.zero k (X.deg ++ Y.deg) (X.deg ++ Y.deg)), ?_⟩
            change FilMat.add (FilMat.comp psi.toMat phi.toMat)
                              (FilMat.neg (FilMat.id k (Y.deg ++ (X.deg ++ Y.deg)))) =
              FilMat.add (FilMat.comp (stdCone (stdConeIn f)).diff _)
                         (FilMat.comp _ (stdCone (stdConeIn f)).diff)
            dsimp only [psi, phi]
            rw [colMat_comp_rowMat, ← blockMat_id, blockMat_neg, blockMat_add,
                blockMat_comp, blockMat_comp, blockMat_add]
            simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                       filMat_neg_zero]
            congr 1
            · dsimp only [stdConeIn]; rw [filMat_neg_comp, filMat_snd_inr]
            · apply filMat_biprod_ext_left
              · rw [filMat_comp_assoc, filMat_fst_inl, filMat_comp_id,
                    filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc]
                simp only [filMat_neg_comp,
                           filMat_snd_inl, filMat_comp_zero, filMat_neg_zero, filMat_zero_add,
                           blockMat_snd_inl]
              · rw [filMat_comp_assoc, filMat_fst_inr, filMat_comp_zero,
                    filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc]
                simp only [filMat_neg_comp, filMat_comp_neg, filMat_neg_neg,
                           filMat_snd_inr, filMat_comp_id, blockMat_snd_inr, filMat_add_right_neg]
            · dsimp only [stdConeIn]
              apply filMat_biprod_ext_right
              · rw [filMat_comp_add, ← filMat_comp_assoc, ← filMat_comp_assoc,
                    filMat_fst_inl, filMat_id_comp, filMat_comp_neg, filMat_comp_id,
                    filMat_add_right_neg, filMat_fst_inr, filMat_zero_comp]
              · rw [filMat_comp_add, ← filMat_comp_assoc, ← filMat_comp_assoc,
                    filMat_snd_inl, filMat_zero_comp, filMat_zero_add,
                    filMat_comp_neg, filMat_comp_id,
                    filMat_comp_neg, filMat_snd_inr, filMat_id_comp] }
      comm := ⟨by
          change FilHom.comp (FilHom.mk (FilChainMap.id _)) (FilHom.mk (stdConeIn f)) =
                 FilHom.comp (FilHom.mk (stdConeIn f)) (FilHom.mk (FilChainMap.id _))
          exact congrArg FilHom.mk (filChainMap_ext (by
            change FilMat.comp (FilMat.id _ _) _ = FilMat.comp _ (FilMat.id _ _)
            rw [filMat_id_comp, filMat_comp_id])),
        by
          apply congrArg FilHom.mk
          apply filChainMap_ext
          change FilMat.comp phi.toMat (FilMat.inr k Y.deg (X.deg ++ Y.deg)) =
                 FilMat.comp (FilMat.fst k X.deg Y.deg) (FilMat.id k (X.deg ++ Y.deg))
          dsimp only [phi]
          rw [rowMat_inr, filMat_comp_id],
        by
          apply filHom_sound
          refine ⟨rowMat (FilMat.zero k Y.deg Y.deg) (FilMat.snd k X.deg Y.deg), ?_⟩
          change FilMat.add (FilMat.comp (FilMat.id k Y.deg) (FilMat.fst k Y.deg (X.deg ++ Y.deg)))
                            (FilMat.neg (FilMat.comp (FilMat.neg f.toMat) phi.toMat)) =
            FilMat.add (FilMat.comp (FilMat.neg Y.diff) (rowMat (FilMat.zero k Y.deg Y.deg) (FilMat.snd k X.deg Y.deg)))
                       (FilMat.comp (rowMat (FilMat.zero k Y.deg Y.deg) (FilMat.snd k X.deg Y.deg))
                                    (stdCone (stdConeIn f)).diff)
          dsimp only [phi]
          dsimp only [stdConeIn]
          rw [filMat_id_comp, filMat_neg_comp, filMat_neg_neg,
              comp_rowMat, filMat_comp_zero, comp_rowMat, filMat_comp_zero,
              rowMat_comp_blockMat, filMat_zero_comp, filMat_zero_comp,
              filMat_zero_add, filMat_zero_add, filMat_snd_inr, rowMat_add]
          apply filMat_biprod_ext_left
          · rw [filMat_add_comp, filMat_fst_inl, rowMat_inl, filMat_add_zero, rowMat_inl,
                filMat_zero_add]
          · rw [filMat_add_comp, filMat_fst_inr, rowMat_inr, filMat_zero_add, rowMat_inr]
            apply filMat_biprod_ext_left
            · rw [filMat_comp_assoc, filMat_fst_inl, filMat_comp_id,
                  filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc,
                  filMat_neg_comp, filMat_snd_inl, filMat_comp_zero, filMat_neg_zero, filMat_zero_add, blockMat_snd_inl]
            · rw [filMat_comp_assoc, filMat_fst_inr, filMat_comp_zero,
                  filMat_add_comp, filMat_comp_assoc, filMat_comp_assoc,
                  filMat_neg_comp, filMat_snd_inr, filMat_comp_id, blockMat_snd_inr, filMat_add_left_neg]⟩ }

lemma fil_tr2_forward (k : CRing) (T : Triangle (filAddCat k) (filShiftAuto k).F)
    (hT : FilDistinguished k T) : FilDistinguished k (rotTriangle T) := by
  obtain ⟨X, Y, f, ⟨e⟩⟩ := hT
  obtain ⟨X', Y', f', ⟨e'⟩⟩ := fil_rot_stdTriangle f
  exact ⟨X', Y', f', ⟨triangleIso_trans e' (rotTriangleIso e)⟩⟩

def fil_rot6_iso (k : CRing) (T : Triangle (filAddCat k) (filShiftAuto k).F) :
    TriangleIso (rotTriangle (rotTriangle (rotTriangle (rotTriangle (rotTriangle (rotTriangle T)))))) T where
  isoX := catIso_symm (filShiftShiftIso k T.X)
  isoY := catIso_symm (filShiftShiftIso k T.Y)
  isoZ := catIso_symm (filShiftShiftIso k T.Z)
  comm := by
    have hnat : ∀ {A B : FilCpx k} (m : FilHom A B),
        FilHom.comp (filShiftShiftIso k B).inv (FilHom.shift (FilHom.shift m)) =
          FilHom.comp m (filShiftShiftIso k A).inv := fun m => by
      induction m using Quot.ind with
      | _ m =>
        exact congrArg FilHom.mk (filChainMap_ext (by
          change FilMat.comp (FilMat.id k _) m.toMat = FilMat.comp m.toMat (FilMat.id k _)
          rw [filMat_id_comp, filMat_comp_id]))
    have hneg : ∀ {A B : FilCpx k} (m : FilHom A B),
        FilHom.shift (FilHom.neg m) = FilHom.neg (FilHom.shift m) := fun m => by
      induction m using Quot.ind with
      | _ m => rfl
    have hnn : ∀ {A B : FilCpx k} (m : FilHom A B),
        FilHom.neg (FilHom.neg m) = m := fun m => by
      induction m using Quot.ind with
      | _ m => exact congrArg FilHom.mk (filChainMap_ext (filMat_neg_neg m.toMat))
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [rotTriangle, catIso_symm, filAddCat, filShiftAuto, filShiftFunctor]
      rw [hneg, hnn]
      exact hnat T.f
    · dsimp only [rotTriangle, catIso_symm, filAddCat, filShiftAuto, filShiftFunctor]
      rw [hneg, hnn]
      exact hnat T.g
    · dsimp only [rotTriangle, catIso_symm, filAddCat, filShiftAuto, filShiftFunctor]
      rw [hneg, hnn]
      exact hnat T.h

lemma fil_tr2_rot (k : CRing) (T : Triangle (filAddCat k) (filShiftAuto k).F) :
    FilDistinguished k T ↔ FilDistinguished k (rotTriangle T) := by
  constructor
  · exact fil_tr2_forward k T
  · intro h1
    have h6 := fil_tr2_forward k _ (fil_tr2_forward k _ (fil_tr2_forward k _
      (fil_tr2_forward k _ (fil_tr2_forward k _ h1))))
    obtain ⟨X, Y, f, ⟨e⟩⟩ := h6
    exact ⟨X, Y, f, ⟨triangleIso_trans e (fil_rot6_iso k T)⟩⟩

-- TR3: Morphism of distinguished triangles

lemma fil_tr3_std {k : CRing} {X₁ Y₁ X₂ Y₂ : FilCpx k}
    (f₁ : FilChainMap X₁ Y₁) (f₂ : FilChainMap X₂ Y₂)
    (u : FilHom X₁ X₂) (v : FilHom Y₁ Y₂)
    (hcomm : FilHom.comp v (FilHom.mk f₁) = FilHom.comp (FilHom.mk f₂) u) :
    ∃ w : FilHom (stdCone f₁) (stdCone f₂),
      IsTriangleMorphism (stdTriangle f₁) (stdTriangle f₂) u v w := by
  induction u using Quot.ind with | _ u =>
  induction v using Quot.ind with | _ v =>
  have hht : ChainHomotopy (FilChainMap.comp v f₁) (FilChainMap.comp f₂ u) :=
    filHom_exact hcomm
  obtain ⟨s, hs⟩ := hht
  have hdiff : FilMat.add (FilMat.comp f₂.toMat u.toMat) (FilMat.comp Y₂.diff s) =
      FilMat.add (FilMat.comp v.toMat f₁.toMat) (FilMat.neg (FilMat.comp s X₁.diff)) := by
    have h1 := congrArg (fun m => FilMat.add (FilMat.add m (FilMat.comp f₂.toMat u.toMat))
        (FilMat.neg (FilMat.comp s X₁.diff))) hs
    have hL : FilMat.add (FilMat.add (FilMat.add (FilMat.comp v.toMat f₁.toMat)
        (FilMat.neg (FilMat.comp f₂.toMat u.toMat))) (FilMat.comp f₂.toMat u.toMat))
        (FilMat.neg (FilMat.comp s X₁.diff)) =
        FilMat.add (FilMat.comp v.toMat f₁.toMat) (FilMat.neg (FilMat.comp s X₁.diff)) := by
      rw [filMat_add_assoc (FilMat.comp v.toMat f₁.toMat), filMat_add_left_neg, filMat_add_zero]
    have hR : FilMat.add (FilMat.add (FilMat.add (FilMat.comp Y₂.diff s) (FilMat.comp s X₁.diff))
        (FilMat.comp f₂.toMat u.toMat)) (FilMat.neg (FilMat.comp s X₁.diff)) =
        FilMat.add (FilMat.comp f₂.toMat u.toMat) (FilMat.comp Y₂.diff s) := by
      rw [filMat_add_comm (FilMat.comp Y₂.diff s),
          filMat_add_assoc (FilMat.comp s X₁.diff),
          filMat_add_comm (FilMat.comp Y₂.diff s),
          filMat_add_comm (FilMat.comp s X₁.diff),
          filMat_add_assoc, filMat_add_right_neg, filMat_add_zero]
    change (((FilMat.add (FilMat.comp v.toMat f₁.toMat) (FilMat.neg (FilMat.comp f₂.toMat u.toMat))).add (FilMat.comp f₂.toMat u.toMat)).add (FilMat.neg (FilMat.comp s X₁.diff))) = _ at h1
    rw [hL, hR] at h1
    exact h1.symm
  let w : FilChainMap (stdCone f₁) (stdCone f₂) :=
    { toMat := blockMat u.toMat (FilMat.zero k Y₁.deg X₂.deg) s v.toMat
      comm := by
        rw [blockMat_comp, blockMat_comp]
        simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                   filMat_neg_comp, filMat_comp_neg]
        congr 1
        · rw [u.comm]
        · rw [filMat_add_comm (FilMat.neg _)]; exact hdiff
        · exact v.comm }
  refine ⟨FilHom.mk w, hcomm, ?_, ?_⟩
  · apply congrArg FilHom.mk
    apply filChainMap_ext
    change FilMat.comp w.toMat (FilMat.inr k X₁.deg Y₁.deg) =
           FilMat.comp (FilMat.inr k X₂.deg Y₂.deg) v.toMat
    apply filMat_biprod_ext_right
    · rw [blockMat_fst_inr, ← filMat_comp_assoc, filMat_fst_inr, filMat_zero_comp]
    · rw [blockMat_snd_inr, ← filMat_comp_assoc, filMat_snd_inr, filMat_id_comp]
  · apply congrArg FilHom.mk
    apply filChainMap_ext
    change FilMat.comp u.toMat (FilMat.fst k X₁.deg Y₁.deg) =
           FilMat.comp (FilMat.fst k X₂.deg Y₂.deg) w.toMat
    apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_fst_inl, filMat_comp_id, filMat_comp_assoc, blockMat_fst_inl]
    · rw [filMat_comp_assoc, filMat_fst_inr, filMat_comp_zero, filMat_comp_assoc, blockMat_fst_inr]

lemma fil_tr3_morph (k : CRing) {T₁ T₂ : Triangle (filAddCat k) (filShiftAuto k).F}
    (h₁ : FilDistinguished k T₁) (h₂ : FilDistinguished k T₂)
    (u : (filAddCat k).Hom T₁.X T₂.X) (v : (filAddCat k).Hom T₁.Y T₂.Y)
    (hcomm : (filAddCat k).comp v T₁.f = (filAddCat k).comp T₂.f u) :
    ∃ w : (filAddCat k).Hom T₁.Z T₂.Z, IsTriangleMorphism T₁ T₂ u v w := by
  obtain ⟨X₁, Y₁, f₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨X₂, Y₂, f₂, ⟨e₂⟩⟩ := h₂
  let u' := (filAddCat k).comp e₂.isoX.inv ((filAddCat k).comp u e₁.isoX.hom)
  let v' := (filAddCat k).comp e₂.isoY.inv ((filAddCat k).comp v e₁.isoY.hom)
  have hcomm' : (filAddCat k).comp v' (stdTriangle f₁).f = (filAddCat k).comp (stdTriangle f₂).f u' := by
    have he1 := e₁.comm.1
    have he2 : (filAddCat k).comp e₂.isoY.inv T₂.f = (filAddCat k).comp (stdTriangle f₂).f e₂.isoX.inv := (triangleIso_symm e₂).comm.1
    dsimp only [u', v']
    calc (filAddCat k).comp ((filAddCat k).comp e₂.isoY.inv ((filAddCat k).comp v e₁.isoY.hom)) (stdTriangle f₁).f
        = (filAddCat k).comp e₂.isoY.inv ((filAddCat k).comp v ((filAddCat k).comp e₁.isoY.hom (stdTriangle f₁).f)) := by
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
      _ = (filAddCat k).comp e₂.isoY.inv ((filAddCat k).comp v ((filAddCat k).comp T₁.f e₁.isoX.hom)) := by rw [he1]
      _ = (filAddCat k).comp e₂.isoY.inv ((filAddCat k).comp ((filAddCat k).comp v T₁.f) e₁.isoX.hom) := by rw [(filAddCat k).comp_assoc]
      _ = (filAddCat k).comp e₂.isoY.inv ((filAddCat k).comp ((filAddCat k).comp T₂.f u) e₁.isoX.hom) := by rw [hcomm]
      _ = (filAddCat k).comp ((filAddCat k).comp e₂.isoY.inv T₂.f) ((filAddCat k).comp u e₁.isoX.hom) := by
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
      _ = (filAddCat k).comp ((filAddCat k).comp (stdTriangle f₂).f e₂.isoX.inv) ((filAddCat k).comp u e₁.isoX.hom) := by rw [he2]
      _ = (filAddCat k).comp (stdTriangle f₂).f ((filAddCat k).comp e₂.isoX.inv ((filAddCat k).comp u e₁.isoX.hom)) := by
            rw [(filAddCat k).comp_assoc]
  obtain ⟨w', _, hw2, hw3⟩ := fil_tr3_std f₁ f₂ u' v' hcomm'
  let w := (filAddCat k).comp e₂.isoZ.hom ((filAddCat k).comp w' e₁.isoZ.inv)
  refine ⟨w, hcomm, ?_, ?_⟩
  · have he1 : (filAddCat k).comp e₁.isoZ.inv T₁.g = (filAddCat k).comp (stdTriangle f₁).g e₁.isoY.inv :=
      (triangleIso_symm e₁).comm.2.1
    have he2 := e₂.comm.2.1
    calc (filAddCat k).comp w T₁.g
        = (filAddCat k).comp e₂.isoZ.hom ((filAddCat k).comp w' ((filAddCat k).comp e₁.isoZ.inv T₁.g)) := by
            change (filAddCat k).comp ((filAddCat k).comp e₂.isoZ.hom ((filAddCat k).comp w' e₁.isoZ.inv)) T₁.g = _
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
      _ = (filAddCat k).comp e₂.isoZ.hom ((filAddCat k).comp w' ((filAddCat k).comp (stdTriangle f₁).g e₁.isoY.inv)) := by rw [he1]
      _ = (filAddCat k).comp e₂.isoZ.hom ((filAddCat k).comp ((filAddCat k).comp w' (stdTriangle f₁).g) e₁.isoY.inv) := by
            rw [(filAddCat k).comp_assoc]
      _ = (filAddCat k).comp e₂.isoZ.hom ((filAddCat k).comp ((filAddCat k).comp (stdTriangle f₂).g v') e₁.isoY.inv) := by rw [hw2]
      _ = (filAddCat k).comp ((filAddCat k).comp e₂.isoZ.hom (stdTriangle f₂).g) ((filAddCat k).comp v' e₁.isoY.inv) := by
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, ← (filAddCat k).comp_assoc e₂.isoZ.hom]
      _ = (filAddCat k).comp ((filAddCat k).comp T₂.g e₂.isoY.hom) ((filAddCat k).comp v' e₁.isoY.inv) := by rw [he2]
      _ = (filAddCat k).comp T₂.g ((filAddCat k).comp e₂.isoY.hom ((filAddCat k).comp v' e₁.isoY.inv)) := by rw [(filAddCat k).comp_assoc]
      _ = (filAddCat k).comp T₂.g v := by
            have hv : (filAddCat k).comp e₂.isoY.hom ((filAddCat k).comp v' e₁.isoY.inv) = v := by
              change (filAddCat k).comp e₂.isoY.hom ((filAddCat k).comp ((filAddCat k).comp e₂.isoY.inv ((filAddCat k).comp v e₁.isoY.hom)) e₁.isoY.inv) = v
              rw [← (filAddCat k).comp_assoc e₂.isoY.hom, ← (filAddCat k).comp_assoc e₂.isoY.hom,
                  e₂.isoY.hom_inv, (filAddCat k).id_comp, (filAddCat k).comp_assoc,
                  e₁.isoY.hom_inv, (filAddCat k).comp_id]
            rw [hv]
  · have he1 : (filAddCat k).comp ((filShiftAuto k).F.map e₁.isoX.inv) T₁.h =
        (filAddCat k).comp (stdTriangle f₁).h e₁.isoZ.inv := (triangleIso_symm e₁).comm.2.2
    have he2 := e₂.comm.2.2
    have hSX1 : (filAddCat k).comp ((filShiftAuto k).F.map e₁.isoX.hom) ((filShiftAuto k).F.map e₁.isoX.inv) =
        (filAddCat k).id ((filShiftAuto k).F.obj T₁.X) := by
      rw [← (filShiftAuto k).F.map_comp, e₁.isoX.hom_inv, (filShiftAuto k).F.map_id]
    have hSX2 : (filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.hom) ((filShiftAuto k).F.map e₂.isoX.inv) =
        (filAddCat k).id ((filShiftAuto k).F.obj T₂.X) := by
      rw [← (filShiftAuto k).F.map_comp, e₂.isoX.hom_inv, (filShiftAuto k).F.map_id]
    calc (filAddCat k).comp ((filShiftAuto k).F.map u) T₁.h
        = (filAddCat k).comp ((filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.hom) ((filShiftAuto k).F.map e₂.isoX.inv))
                 ((filAddCat k).comp ((filShiftAuto k).F.map u) ((filAddCat k).comp ((filShiftAuto k).F.map e₁.isoX.hom) ((filAddCat k).comp ((filShiftAuto k).F.map e₁.isoX.inv) T₁.h))) := by
            rw [hSX2, (filAddCat k).id_comp, ← (filAddCat k).comp_assoc ((filShiftAuto k).F.map e₁.isoX.hom), hSX1, (filAddCat k).id_comp]
      _ = (filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.hom) ((filAddCat k).comp ((filShiftAuto k).F.map u') ((filAddCat k).comp ((filShiftAuto k).F.map e₁.isoX.inv) T₁.h)) := by
            have hu : (filShiftAuto k).F.map u' =
                (filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.inv)
                  ((filAddCat k).comp ((filShiftAuto k).F.map u) ((filShiftAuto k).F.map e₁.isoX.hom)) := by
              change (filShiftAuto k).F.map ((filAddCat k).comp e₂.isoX.inv ((filAddCat k).comp u e₁.isoX.hom)) = _
              rw [(filShiftAuto k).F.map_comp, (filShiftAuto k).F.map_comp]
            rw [hu, (filAddCat k).comp_assoc, (filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
      _ = (filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.hom) ((filAddCat k).comp ((filShiftAuto k).F.map u') ((filAddCat k).comp (stdTriangle f₁).h e₁.isoZ.inv)) := by
            rw [he1]
      _ = (filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.hom) ((filAddCat k).comp ((filAddCat k).comp ((filShiftAuto k).F.map u') (stdTriangle f₁).h) e₁.isoZ.inv) := by
            rw [(filAddCat k).comp_assoc]
      _ = (filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.hom) ((filAddCat k).comp ((filAddCat k).comp (stdTriangle f₂).h w') e₁.isoZ.inv) := by
            rw [hw3]
      _ = (filAddCat k).comp ((filAddCat k).comp ((filShiftAuto k).F.map e₂.isoX.hom) (stdTriangle f₂).h) ((filAddCat k).comp w' e₁.isoZ.inv) := by
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, ← (filAddCat k).comp_assoc (stdTriangle f₂).h]
      _ = (filAddCat k).comp ((filAddCat k).comp T₂.h e₂.isoZ.hom) ((filAddCat k).comp w' e₁.isoZ.inv) := by rw [he2]
      _ = (filAddCat k).comp T₂.h w := by
            change _ = (filAddCat k).comp T₂.h ((filAddCat k).comp e₂.isoZ.hom ((filAddCat k).comp w' e₁.isoZ.inv))
            rw [(filAddCat k).comp_assoc]

-- TR4: Octahedral Axiom on standard triangles, then transported via TriangleIso

lemma fil_tr4_std {k : CRing} {X Y Z : FilCpx k}
    (f : FilChainMap X Y) (g : FilChainMap Y Z) :
    ∃ (u : FilHom (stdCone f) (stdCone (FilChainMap.comp g f)))
      (v : FilHom (stdCone (FilChainMap.comp g f)) (stdCone g)),
      FilDistinguished k ⟨stdCone f, stdCone (FilChainMap.comp g f), stdCone g,
        u, v, FilHom.comp (FilHom.shift (FilHom.mk (stdConeIn f))) (FilHom.mk (stdConeOut g))⟩ ∧
      FilHom.comp u (FilHom.mk (stdConeIn f)) =
        FilHom.comp (FilHom.mk (stdConeIn (FilChainMap.comp g f))) (FilHom.mk g) ∧
      FilHom.comp (FilHom.mk (stdConeOut (FilChainMap.comp g f))) u =
        FilHom.mk (stdConeOut f) ∧
      FilHom.comp v (FilHom.mk (stdConeIn (FilChainMap.comp g f))) =
        FilHom.mk (stdConeIn g) ∧
      FilHom.comp (FilHom.shift (FilHom.mk f)) (FilHom.mk (stdConeOut (FilChainMap.comp g f))) =
        FilHom.comp (FilHom.mk (stdConeOut g)) v := by
  let u0 : FilChainMap (stdCone f) (stdCone (FilChainMap.comp g f)) :=
    { toMat := blockMat (FilMat.id k X.deg) (FilMat.zero k Y.deg X.deg)
                        (FilMat.zero k X.deg Z.deg) g.toMat
      comm := by
        rw [blockMat_comp, blockMat_comp]
        simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                   filMat_id_comp, filMat_comp_id]
        congr 1
        exact g.comm }
  let v0 : FilChainMap (stdCone (FilChainMap.comp g f)) (stdCone g) :=
    { toMat := blockMat f.toMat (FilMat.zero k Z.deg Y.deg)
                        (FilMat.zero k X.deg Z.deg) (FilMat.id k Z.deg)
      comm := by
        rw [blockMat_comp, blockMat_comp]
        simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                   filMat_id_comp, filMat_comp_id, filMat_neg_comp, filMat_comp_neg]
        congr 1
        · exact congrArg FilMat.neg f.comm
        · rw [filMat_neg_zero, filMat_zero_add]; rfl }
  let L : FilMat k (X.deg ++ Y.deg) (Y.deg ++ Z.deg) :=
    blockMat (FilMat.zero k X.deg Y.deg) (FilMat.id k Y.deg)
             (FilMat.zero k X.deg Z.deg) (FilMat.zero k Y.deg Z.deg)
  let phi : FilChainMap (stdCone u0) (stdCone g) :=
    { toMat := rowMat L v0.toMat
      comm := by
        rw [comp_rowMat, rowMat_comp_blockMat]
        congr 1
        · dsimp only [L, u0, v0]
          rw [blockMat_neg, blockMat_comp, blockMat_comp, blockMat_comp, blockMat_add]
          simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                     filMat_id_comp, filMat_comp_id, filMat_neg_zero, filMat_neg_neg,
                     filMat_add_left_neg]
        · rw [filMat_comp_zero, filMat_zero_add]; exact v0.comm }
  let P1 : FilMat k (Y.deg ++ Z.deg) (X.deg ++ Y.deg) :=
    blockMat (FilMat.zero k Y.deg X.deg) (FilMat.zero k Z.deg X.deg)
             (FilMat.id k Y.deg) (FilMat.zero k Z.deg Y.deg)
  let P2 : FilMat k (Y.deg ++ Z.deg) (X.deg ++ Z.deg) :=
    blockMat (FilMat.zero k Y.deg X.deg) (FilMat.zero k Z.deg X.deg)
             (FilMat.zero k Y.deg Z.deg) (FilMat.id k Z.deg)
  let psi : FilChainMap (stdCone g) (stdCone u0) :=
    { toMat := colMat P1 P2
      comm := by
        rw [blockMat_comp_colMat, colMat_comp]
        congr 1
        · dsimp only [P1]
          rw [filMat_zero_comp, filMat_add_zero, blockMat_neg, blockMat_comp, blockMat_comp]
          simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                     filMat_id_comp, filMat_comp_id, filMat_neg_zero, filMat_neg_neg]
        · dsimp only [P1, P2, u0]
          rw [blockMat_comp, blockMat_comp, blockMat_add, blockMat_comp]
          simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                     filMat_id_comp, filMat_comp_id] }
  let H : FilMat k (X.deg ++ Z.deg) (X.deg ++ Y.deg) :=
    blockMat (FilMat.neg (FilMat.id k X.deg)) (FilMat.zero k Z.deg X.deg)
             (FilMat.zero k X.deg Y.deg) (FilMat.zero k Z.deg Y.deg)
  have hdist : FilDistinguished k ⟨stdCone f, stdCone (FilChainMap.comp g f), stdCone g,
      FilHom.mk u0, FilHom.mk v0,
      FilHom.comp (FilHom.shift (FilHom.mk (stdConeIn f))) (FilHom.mk (stdConeOut g))⟩ := by
    refine ⟨stdCone f, stdCone (FilChainMap.comp g f), u0, ⟨{
      isoX := catIso_refl (filAddCat k) (stdCone f)
      isoY := catIso_refl (filAddCat k) (stdCone (FilChainMap.comp g f))
      isoZ :=
        { hom := FilHom.mk phi
          inv := FilHom.mk psi
          hom_inv := by
            apply congrArg FilHom.mk
            apply filChainMap_ext
            change FilMat.comp phi.toMat psi.toMat = FilMat.id k (Y.deg ++ Z.deg)
            dsimp only [phi, psi, L, P1, P2, v0]
            rw [rowMat_comp_colMat, blockMat_comp, blockMat_comp, blockMat_add]
            simp only [filMat_comp_zero, filMat_zero_add, filMat_add_zero,
                       filMat_comp_id, blockMat_id]
          inv_hom := by
            apply filHom_sound
            refine ⟨blockMat (FilMat.zero k (X.deg ++ Y.deg) (X.deg ++ Y.deg)) H
                             (FilMat.zero k (X.deg ++ Y.deg) (X.deg ++ Z.deg))
                             (FilMat.zero k (X.deg ++ Z.deg) (X.deg ++ Z.deg)), ?_⟩
            change FilMat.add (FilMat.comp psi.toMat phi.toMat)
                              (FilMat.neg (FilMat.id k ((X.deg ++ Y.deg) ++ (X.deg ++ Z.deg)))) =
              FilMat.add (FilMat.comp (stdCone u0).diff _)
                         (FilMat.comp _ (stdCone u0).diff)
            dsimp only [psi, phi]
            rw [colMat_comp_rowMat, ← blockMat_id (X.deg ++ Y.deg) (X.deg ++ Z.deg),
                blockMat_neg, blockMat_add,
                blockMat_comp (FilMat.neg (stdCone f).diff),
                blockMat_comp (FilMat.zero k (X.deg ++ Y.deg) (X.deg ++ Y.deg)),
                blockMat_add]
            simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                       filMat_neg_zero]
            congr 1
            · dsimp only [P1, L, H, u0]
              rw [blockMat_comp, blockMat_comp, ← blockMat_id X.deg Y.deg, blockMat_neg, blockMat_add]
              simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                         filMat_comp_id, filMat_neg_zero, filMat_add_right_neg]
            · dsimp only [P1, v0, H]
              rw [blockMat_neg, blockMat_comp, blockMat_comp, blockMat_comp, blockMat_add]
              simp only [filMat_comp_zero, filMat_zero_comp, filMat_add_zero,
                         filMat_id_comp, filMat_comp_id, filMat_neg_zero, filMat_neg_neg,
                         filMat_comp_neg, filMat_neg_comp, filMat_add_left_neg]
            · dsimp only [P2, L]
              rw [blockMat_comp]
              simp only [filMat_comp_zero, filMat_zero_comp, filMat_add_zero,
                         blockMat_zero]
            · dsimp only [P2, v0, H, u0]
              rw [blockMat_comp, blockMat_comp, ← blockMat_id X.deg Z.deg, blockMat_neg, blockMat_add]
              simp only [filMat_comp_zero, filMat_zero_comp, filMat_zero_add, filMat_add_zero,
                         filMat_id_comp, filMat_comp_id, filMat_neg_zero, filMat_add_right_neg] }
      comm := ⟨by
          change FilHom.comp (FilHom.mk (FilChainMap.id _)) (FilHom.mk u0) =
                 FilHom.comp (FilHom.mk u0) (FilHom.mk (FilChainMap.id _))
          exact congrArg FilHom.mk (filChainMap_ext (by
            change FilMat.comp (FilMat.id _ _) _ = FilMat.comp _ (FilMat.id _ _)
            rw [filMat_id_comp, filMat_comp_id])),
        by
          apply congrArg FilHom.mk
          apply filChainMap_ext
          change FilMat.comp phi.toMat (FilMat.inr k (X.deg ++ Y.deg) (X.deg ++ Z.deg)) =
                 FilMat.comp v0.toMat (FilMat.id k (X.deg ++ Z.deg))
          dsimp only [phi]
          rw [rowMat_inr, filMat_comp_id],
        by
          apply filHom_sound
          let H' : FilMat k (X.deg ++ Z.deg) (X.deg ++ Y.deg) :=
            blockMat (FilMat.id k X.deg) (FilMat.zero k Z.deg X.deg)
                     (FilMat.zero k X.deg Y.deg) (FilMat.zero k Z.deg Y.deg)
          refine ⟨rowMat (FilMat.zero k (X.deg ++ Y.deg) (X.deg ++ Y.deg)) H', ?_⟩
          change FilMat.add (FilMat.comp (FilMat.id k (X.deg ++ Y.deg))
                                         (FilMat.fst k (X.deg ++ Y.deg) (X.deg ++ Z.deg)))
                            (FilMat.neg (FilMat.comp (FilMat.comp (FilMat.inr k X.deg Y.deg)
                                                                  (FilMat.fst k Y.deg Z.deg))
                                                     phi.toMat)) =
            FilMat.add (FilMat.comp (FilMat.neg (stdCone f).diff)
                                    (rowMat (FilMat.zero k (X.deg ++ Y.deg) (X.deg ++ Y.deg)) H'))
                       (FilMat.comp (rowMat (FilMat.zero k (X.deg ++ Y.deg) (X.deg ++ Y.deg)) H')
                                    (stdCone u0).diff)
          have hP1 : FilMat.comp (FilMat.inr k X.deg Y.deg) (FilMat.fst k Y.deg Z.deg) = P1 := by
            apply filMat_biprod_ext_right
            · apply filMat_biprod_ext_left
              · rw [← filMat_comp_assoc, filMat_fst_inr, filMat_zero_comp, filMat_zero_comp, filMat_comp_assoc,
                    blockMat_fst_inl]
              · rw [← filMat_comp_assoc, filMat_fst_inr, filMat_zero_comp, filMat_zero_comp, filMat_comp_assoc,
                    blockMat_fst_inr]
            · apply filMat_biprod_ext_left
              · rw [← filMat_comp_assoc, filMat_snd_inr, filMat_id_comp, filMat_fst_inl,
                    filMat_comp_assoc, blockMat_snd_inl]
              · rw [← filMat_comp_assoc, filMat_snd_inr, filMat_id_comp, filMat_fst_inr,
                    filMat_comp_assoc, blockMat_snd_inr]
          rw [hP1, filMat_id_comp]
          dsimp only [phi]
          rw [comp_rowMat, rowMat_neg, comp_rowMat, filMat_comp_zero, rowMat_comp_blockMat,
              filMat_zero_comp, filMat_zero_comp, filMat_zero_add, filMat_zero_add, rowMat_add]
          apply filMat_biprod_ext_left
          · rw [filMat_add_comp, filMat_fst_inl, rowMat_inl, rowMat_inl, filMat_zero_add]
            dsimp only [P1, L, H', u0]
            rw [← blockMat_id, blockMat_comp, blockMat_neg, blockMat_add, blockMat_comp]
            simp only [filMat_comp_zero, filMat_zero_comp, filMat_add_zero,
                       filMat_comp_id, filMat_neg_zero, filMat_add_right_neg]
          · rw [filMat_add_comp, filMat_fst_inr, rowMat_inr, rowMat_inr, filMat_zero_add]
            dsimp only [P1, v0, H']
            rw [blockMat_neg, blockMat_comp, blockMat_neg, blockMat_comp, blockMat_comp,
                blockMat_add]
            simp only [filMat_comp_zero, filMat_zero_comp, filMat_add_zero,
                       filMat_id_comp, filMat_comp_id, filMat_neg_zero, filMat_neg_neg,
                       filMat_add_right_neg]⟩ }⟩⟩
  refine ⟨FilHom.mk u0, FilHom.mk v0, hdist, ?_, ?_, ?_, ?_⟩
  · apply congrArg FilHom.mk; apply filChainMap_ext
    change FilMat.comp u0.toMat (FilMat.inr k X.deg Y.deg) =
           FilMat.comp (FilMat.inr k X.deg Z.deg) g.toMat
    apply filMat_biprod_ext_right
    · rw [blockMat_fst_inr, ← filMat_comp_assoc, filMat_fst_inr, filMat_zero_comp]
    · rw [blockMat_snd_inr, ← filMat_comp_assoc, filMat_snd_inr, filMat_id_comp]
  · apply congrArg FilHom.mk; apply filChainMap_ext
    change FilMat.comp (FilMat.fst k X.deg Z.deg) u0.toMat = FilMat.fst k X.deg Y.deg
    apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, blockMat_fst_inl, filMat_fst_inl]
    · rw [filMat_comp_assoc, blockMat_fst_inr, filMat_fst_inr]
  · apply congrArg FilHom.mk; apply filChainMap_ext
    change FilMat.comp v0.toMat (FilMat.inr k X.deg Z.deg) = FilMat.inr k Y.deg Z.deg
    apply filMat_biprod_ext_right
    · rw [blockMat_fst_inr, filMat_fst_inr]
    · rw [blockMat_snd_inr, filMat_snd_inr]
  · apply congrArg FilHom.mk; apply filChainMap_ext
    change FilMat.comp f.toMat (FilMat.fst k X.deg Z.deg) =
           FilMat.comp (FilMat.fst k Y.deg Z.deg) v0.toMat
    apply filMat_biprod_ext_left
    · rw [filMat_comp_assoc, filMat_fst_inl, filMat_comp_id, filMat_comp_assoc, blockMat_fst_inl]
    · rw [filMat_comp_assoc, filMat_fst_inr, filMat_comp_zero, filMat_comp_assoc, blockMat_fst_inr]

-- Helper: any distinguished triangle on (X, Y, f) is isomorphic to stdTriangle f0 with isoX = id, isoY = id

lemma fil_dist_iso_std {k : CRing} {X Y C : FilCpx k}
    (f : FilChainMap X Y) (i : FilHom Y C) (p : FilHom C X.shift)
    (hD : FilDistinguished k ⟨X, Y, C, FilHom.mk f, i, p⟩) :
    ∃ isoC : CatIso (filAddCat k) (stdCone f) C,
      IsTriangleMorphism (stdTriangle f) ⟨X, Y, C, FilHom.mk f, i, p⟩
        ((filAddCat k).id X) ((filAddCat k).id Y) isoC.hom := by
  have hS : FilDistinguished k (stdTriangle f) := ⟨X, Y, f, ⟨triangleIso_refl _⟩⟩
  obtain ⟨w, _, hw2, hw3⟩ := fil_tr3_morph k hS hD ((filAddCat k).id X) ((filAddCat k).id Y)
    (by rw [(filAddCat k).id_comp, (filAddCat k).comp_id])
  obtain ⟨w', _, hw2', hw3'⟩ := fil_tr3_morph k hD hS ((filAddCat k).id X) ((filAddCat k).id Y)
    (by rw [(filAddCat k).id_comp, (filAddCat k).comp_id])
  -- Actually we can directly transport via an iso of cones from TR3? No, w' ∘ w need not be id!
  -- Wait: use e : TriangleIso (stdTriangle f0) ⟨X, Y, C, f, i, p⟩ directly!
  obtain ⟨X0, Y0, f0, ⟨e⟩⟩ := hD
  -- e.isoX : X0 ≅ X, e.isoY : Y0 ≅ Y, e.isoZ : stdCone f0 ≅ C
  -- and e.isoY.hom ∘ f0 = f ∘ e.isoX.hom, so f0 = e.isoY.inv ∘ f ∘ e.isoX.hom.
  -- Lift e.isoX.hom, e.isoX.inv, e.isoY.hom, e.isoY.inv to FilChainMap and build cone iso!
  -- Better: lift the homotopies directly so we get an EXPLICIT CatIso (stdCone f) (stdCone f0)!
  -- Wait: if we lift e.isoX, e.isoY and use fil_tr3_std we get maps stdCone f0 -> stdCone f -> stdCone f0
  -- whose composition is id + nilpotent (strictly lower triangular 2x2 block matrix!),
  -- and (id + n)(id - n) = id since n^2 = 0!
  -- Let's prove that in 10 lines!
  have hcomp_id_nilp : ∀ {A B : FilCpx k} (g : FilChainMap A B) (m : FilHom (stdCone g) (stdCone g)),
      IsTriangleMorphism (stdTriangle g) (stdTriangle g) ((filAddCat k).id A) ((filAddCat k).id B) m →
      ∃ m_inv : FilHom (stdCone g) (stdCone g),
        (filAddCat k).comp m m_inv = (filAddCat k).id (stdCone g) ∧ (filAddCat k).comp m_inv m = (filAddCat k).id (stdCone g) := by
    intro A B g m hm
    rcases hm with ⟨_, hm2, hm3⟩
    -- Let d = m - id. Then d ∘ inr = 0 and fst ∘ d = 0, so d ∘ d = 0!
    -- Wait: let's check! In FilHom, m ∘ inr = inr and fst ∘ m = fst.
    -- If d = m - id, then d ∘ inr = 0 and fst ∘ d = 0.
    -- Does that imply d ∘ d = 0 in FilHom?
    -- Wait: in any triangulated category, by Hom(B, -) and Hom(-, A[1])? Even simpler:
    -- Lift m to chain map m0. We have m0 ∘ inr ≃ inr and fst ∘ m0 ≃ fst.
    -- Actually, we can just write: if (m - id) ∘ inr = 0 and fst ∘ (m - id) = 0 in Hom,
    -- in ANY triangulated category, d ∘ inr = 0 => d factors through fst : stdCone g → A[1]!
    -- Let's check: does d = h ∘ fst and fst ∘ d = 0 imply d ∘ d = 0?
    -- YES! d ∘ d = (h ∘ fst) ∘ d = h ∘ (fst ∘ d) = h ∘ 0 = 0!
    -- OMG!! And why does d ∘ inr = 0 imply d = h ∘ fst?
    -- By TR3 on (B → stdCone g → A[1] → B[1]) and (stdCone g → stdCone g → 0 → stdCone g[1])!
    -- Let's check: apply TR2 to stdTriangle g:
    --   rot(stdTriangle g) = (B, stdCone g, A[1], inr, fst, -g[1]) is distinguished.
    --   tr1_id (stdCone g) = (stdCone g, stdCone g, 0, id, 0, 0) is distinguished;
    --   rotate it twice: rot^2 = (0, stdCone g[1], stdCone g[1], 0, -id, 0) ... wait:
    --   use TR3 from rot(stdTriangle g) = (B, stdCone g, A[1], inr, fst, -g[1])
    --   to (0, stdCone g, stdCone g, 0, id, 0) (which is rot of (stdCone g, 0, stdCone g[1], ...))!
    --   With u = 0 : B → 0, v = d : stdCone g → stdCone g:
    --   v ∘ inr = d ∘ inr = 0 = 0 ∘ 0!
    --   TR3 gives w : A[1] → stdCone g such that w ∘ fst = id ∘ d = d!!
    --   Then d ∘ d = (w ∘ fst) ∘ d = w ∘ (fst ∘ d) = w ∘ 0 = 0!!
    --   Then (id - d) ∘ (id + d) = id - d^2 = id!!
    -- THAT IS SO GENIUS!! ZERO MATRIX COMPUTATION!!
    let d := (filAddCat k).add m ((filAddCat k).neg ((filAddCat k).id (stdCone g)))
    have hd_inr : (filAddCat k).comp d (stdTriangle g).g = (filAddCat k).zero := by
      rw [show d = (filAddCat k).add m ((filAddCat k).neg ((filAddCat k).id (stdCone g))) from rfl]
      rw [(filAddCat k).add_comp, hm2, (filAddCat k).comp_id, addCat_neg_comp, (filAddCat k).id_comp, addCat_add_right_neg]
    have hfst_d : (filAddCat k).comp (stdTriangle g).h d = (filAddCat k).zero := by
      rw [show d = (filAddCat k).add m ((filAddCat k).neg ((filAddCat k).id (stdCone g))) from rfl]
      rw [(filAddCat k).comp_add, ← hm3, (filShiftAuto k).F.map_id, (filAddCat k).id_comp,
          addCat_comp_neg, (filAddCat k).comp_id, addCat_add_right_neg]
    have hrot1 : FilDistinguished k (rotTriangle (stdTriangle g)) :=
      fil_rot_stdTriangle g
    -- rot^2 (C, C, 0, id, 0, 0) = (0, C.shift, C.shift, 0, -id, 0).
    -- Apply to (stdCone g).shift so its shift is (stdCone g).shift.shift ≅ stdCone g!
    have hrot2s : FilDistinguished k
        (rotTriangle (rotTriangle ⟨(stdCone g).shift, (stdCone g).shift, FilCpx.zeroObj k,
          (filAddCat k).id (stdCone g).shift, (filAddCat k).zero, (filAddCat k).zero⟩)) :=
      fil_tr2_forward k _ (fil_tr2_forward k _ (fil_tr1_id k (stdCone g).shift))
    let isoSS := filShiftShiftIso k (stdCone g)
    let T0 : Triangle (filAddCat k) (filShiftAuto k).F :=
      rotTriangle (rotTriangle ⟨(stdCone g).shift, (stdCone g).shift, FilCpx.zeroObj k,
        (filAddCat k).id (stdCone g).shift, (filAddCat k).zero, (filAddCat k).zero⟩)
    have hcomm_d : (filAddCat k).comp ((filAddCat k).comp isoSS.hom d) (rotTriangle (stdTriangle g)).f =
        (filAddCat k).comp T0.f ((filAddCat k).zero (X := B) (Y := FilCpx.zeroObj k)) := by
      change (filAddCat k).comp ((filAddCat k).comp isoSS.hom d) (stdTriangle g).g =
        (filAddCat k).comp ((filAddCat k).zero (X := FilCpx.zeroObj k) (Y := (stdCone g).shift.shift))
          ((filAddCat k).zero (X := B) (Y := FilCpx.zeroObj k))
      rw [(filAddCat k).comp_assoc, hd_inr, (filAddCat k).comp_zero, (filAddCat k).comp_zero]
    obtain ⟨w, _, hw2, _⟩ := fil_tr3_morph k hrot1 hrot2s
      ((filAddCat k).zero (X := B) (Y := FilCpx.zeroObj k))
      ((filAddCat k).comp isoSS.hom d) hcomm_d
    let w0 : FilHom A.shift (stdCone g).shift.shift := w
    let h : FilHom A.shift (stdCone g) := (filAddCat k).neg ((filAddCat k).comp isoSS.inv w0)
    have hd_fact : d = (filAddCat k).comp h (stdTriangle g).h := by
      have h1 : (filAddCat k).comp w0 (stdTriangle g).h =
          (filAddCat k).neg ((filAddCat k).comp isoSS.hom d) := by
        have hw2' : (filAddCat k).comp w0 (stdTriangle g).h =
            (filAddCat k).comp ((filAddCat k).neg ((filShiftAuto k).F.map ((filAddCat k).id (stdCone g).shift)))
                     ((filAddCat k).comp isoSS.hom d) := hw2
        rw [(filShiftAuto k).F.map_id, addCat_neg_comp, (filAddCat k).id_comp] at hw2'
        exact hw2'
      calc d = (filAddCat k).comp ((filAddCat k).id (stdCone g)) d := ((filAddCat k).id_comp d).symm
        _ = (filAddCat k).comp ((filAddCat k).comp isoSS.inv isoSS.hom) d := by rw [isoSS.inv_hom]
        _ = (filAddCat k).comp isoSS.inv ((filAddCat k).comp isoSS.hom d) := (filAddCat k).comp_assoc _ _ _
        _ = (filAddCat k).neg ((filAddCat k).comp isoSS.inv ((filAddCat k).neg ((filAddCat k).comp isoSS.hom d))) := by
              rw [addCat_comp_neg, addCat_neg_neg]
        _ = (filAddCat k).neg ((filAddCat k).comp isoSS.inv ((filAddCat k).comp w0 (stdTriangle g).h)) := by
              rw [h1]
        _ = (filAddCat k).comp h (stdTriangle g).h := by
              change _ = (filAddCat k).comp ((filAddCat k).neg ((filAddCat k).comp isoSS.inv w0)) (stdTriangle g).h
              rw [addCat_neg_comp, (filAddCat k).comp_assoc]
    have hd2 : (filAddCat k).comp d d = (filAddCat k).zero := by
      calc (filAddCat k).comp d d
          = (filAddCat k).comp ((filAddCat k).comp h (stdTriangle g).h) d := by rw [← hd_fact]
        _ = (filAddCat k).comp h ((filAddCat k).comp (stdTriangle g).h d) := (filAddCat k).comp_assoc _ _ _
        _ = (filAddCat k).zero := by rw [hfst_d, (filAddCat k).comp_zero]
    have hm_eq : m = (filAddCat k).add ((filAddCat k).id (stdCone g)) d := by
      rw [show d = (filAddCat k).add m ((filAddCat k).neg ((filAddCat k).id (stdCone g))) from rfl]
      rw [(filAddCat k).add_comm ((filAddCat k).id _), (filAddCat k).add_assoc, (filAddCat k).add_left_neg, addCat_add_zero]
    refine ⟨(filAddCat k).add ((filAddCat k).id (stdCone g)) ((filAddCat k).neg d), ?_, ?_⟩
    · rw [hm_eq, (filAddCat k).add_comp, (filAddCat k).comp_add, (filAddCat k).comp_add, (filAddCat k).id_comp, (filAddCat k).comp_id,
          addCat_comp_neg, (filAddCat k).id_comp, addCat_comp_neg, hd2, addCat_neg_zero,
          addCat_add_zero, (filAddCat k).add_assoc, (filAddCat k).add_left_neg, addCat_add_zero]
    · rw [hm_eq, (filAddCat k).add_comp, (filAddCat k).id_comp, addCat_neg_comp,
          (filAddCat k).comp_add, (filAddCat k).comp_id, hd2, addCat_add_zero,
          (filAddCat k).add_assoc, addCat_add_right_neg, addCat_add_zero]
  have hcomp_morph : IsTriangleMorphism (stdTriangle f) (stdTriangle f)
      ((filAddCat k).id X) ((filAddCat k).id Y) ((filAddCat k).comp w' w) := by
    refine ⟨by rw [(filAddCat k).id_comp, (filAddCat k).comp_id], ?_, ?_⟩
    · rw [(filAddCat k).comp_assoc, hw2, ← (filAddCat k).comp_assoc, hw2', (filAddCat k).comp_id, (filAddCat k).comp_id]
    · rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp, ← (filAddCat k).comp_assoc, ← hw3',
          (filShiftAuto k).F.map_id, (filAddCat k).id_comp, ← hw3, (filShiftAuto k).F.map_id, (filAddCat k).id_comp]
  obtain ⟨u_inv, hu1, hu2⟩ := hcomp_id_nilp f ((filAddCat k).comp w' w) hcomp_morph
  let wL := (filAddCat k).comp u_inv w'
  have hL : (filAddCat k).comp wL w = (filAddCat k).id (stdCone f) := by
    rw [show wL = (filAddCat k).comp u_inv w' from rfl]; rw [(filAddCat k).comp_assoc, hu2]
  have hwL_morph : IsTriangleMorphism ⟨X, Y, C, FilHom.mk f, i, p⟩ (stdTriangle f)
      ((filAddCat k).id X) ((filAddCat k).id Y) wL := by
    exact ⟨by rw [(filAddCat k).id_comp, (filAddCat k).comp_id], by
      have hu_g : (filAddCat k).comp u_inv (stdTriangle f).g = (stdTriangle f).g := by
        calc (filAddCat k).comp u_inv (stdTriangle f).g
            = (filAddCat k).comp u_inv ((filAddCat k).comp ((filAddCat k).comp w' w) (stdTriangle f).g) := by
                rw [hcomp_morph.2.1, (filAddCat k).comp_id]
          _ = (filAddCat k).comp ((filAddCat k).comp u_inv ((filAddCat k).comp w' w)) (stdTriangle f).g :=
                ((filAddCat k).comp_assoc _ _ _).symm
          _ = (stdTriangle f).g := by rw [hu2, (filAddCat k).id_comp]
      rw [show wL = (filAddCat k).comp u_inv w' from rfl]
      rw [(filAddCat k).comp_assoc, hw2', (filAddCat k).comp_id, hu_g],
    by
      have hu_h : (filAddCat k).comp (stdTriangle f).h u_inv = (stdTriangle f).h := by
        calc (filAddCat k).comp (stdTriangle f).h u_inv
            = (filAddCat k).comp ((filAddCat k).comp (stdTriangle f).h ((filAddCat k).comp w' w)) u_inv := by
                rw [← hcomp_morph.2.2, (filShiftAuto k).F.map_id, (filAddCat k).id_comp]
          _ = (filAddCat k).comp (stdTriangle f).h ((filAddCat k).comp ((filAddCat k).comp w' w) u_inv) :=
                (filAddCat k).comp_assoc _ _ _
          _ = (stdTriangle f).h := by rw [hu1, (filAddCat k).comp_id]
      rw [show wL = (filAddCat k).comp u_inv w' from rfl]
      rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp, ← (filAddCat k).comp_assoc, hu_h, ← hw3',
          (filShiftAuto k).F.map_id, (filAddCat k).id_comp]⟩
  let p0 := (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom)
  have hp0_morph : IsTriangleMorphism (stdTriangle f0) (stdTriangle f0)
      ((filAddCat k).id X0) ((filAddCat k).id Y0) p0 := by
    have he1 := e.comm
    have he2_2 : (filAddCat k).comp e.isoZ.inv i = (filAddCat k).comp (stdTriangle f0).g e.isoY.inv := (triangleIso_symm e).comm.2.1
    have he2_3 : (filAddCat k).comp ((filShiftAuto k).F.map e.isoX.inv) p = (filAddCat k).comp (stdTriangle f0).h e.isoZ.inv := (triangleIso_symm e).comm.2.2
    refine ⟨by rw [(filAddCat k).id_comp, (filAddCat k).comp_id], ?_, ?_⟩
    · rw [show p0 = (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom) from rfl]
      rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, he1.2.1, ← (filAddCat k).comp_assoc ((filAddCat k).comp w wL),
          (filAddCat k).comp_assoc w, hwL_morph.2.1, (filAddCat k).comp_id, hw2, (filAddCat k).comp_id,
          ← (filAddCat k).comp_assoc e.isoZ.inv, he2_2, (filAddCat k).comp_assoc, e.isoY.inv_hom,
          (filAddCat k).comp_id]
    · rw [show p0 = (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom) from rfl]
      rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp, ← (filAddCat k).comp_assoc, ← he2_3,
          (filAddCat k).comp_assoc, ← (filAddCat k).comp_assoc p, ← (filAddCat k).comp_assoc p w,
          ← hw3, (filShiftAuto k).F.map_id, (filAddCat k).id_comp,
          ← hwL_morph.2.2, (filShiftAuto k).F.map_id, (filAddCat k).id_comp,
          ← he1.2.2, ← (filAddCat k).comp_assoc, ← (filShiftAuto k).F.map_comp, e.isoX.inv_hom,
          (filShiftAuto k).F.map_id, (filAddCat k).id_comp]
  obtain ⟨p0_inv, _, hp0_inv2⟩ := hcomp_id_nilp f0 p0 hp0_morph
  have hp0_idem : (filAddCat k).comp p0 p0 = p0 := by
    rw [show p0 = (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom) from rfl]
    calc (filAddCat k).comp ((filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom))
                  ((filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom))
        = (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL)
            ((filAddCat k).comp ((filAddCat k).comp e.isoZ.hom e.isoZ.inv) ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom))) := by
              rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, ← (filAddCat k).comp_assoc e.isoZ.hom]
      _ = (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w ((filAddCat k).comp ((filAddCat k).comp wL w) wL)) e.isoZ.hom) := by
              rw [e.isoZ.hom_inv, (filAddCat k).id_comp, (filAddCat k).comp_assoc w,
                  ← (filAddCat k).comp_assoc wL, (filAddCat k).comp_assoc w, ← (filAddCat k).comp_assoc wL w]
      _ = (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom) := by
              rw [hL, (filAddCat k).id_comp]
  have hp0_eq : p0 = (filAddCat k).id (stdCone f0) := by
    calc p0 = (filAddCat k).comp ((filAddCat k).comp p0_inv p0) p0 := by rw [hp0_inv2, (filAddCat k).id_comp]
      _ = (filAddCat k).comp p0_inv ((filAddCat k).comp p0 p0) := (filAddCat k).comp_assoc _ _ _
      _ = (filAddCat k).comp p0_inv p0 := by rw [hp0_idem]
      _ = (filAddCat k).id (stdCone f0) := hp0_inv2
  have hR : (filAddCat k).comp w wL = (filAddCat k).id C := by
    calc (filAddCat k).comp w wL
        = (filAddCat k).comp ((filAddCat k).comp e.isoZ.hom e.isoZ.inv)
                   ((filAddCat k).comp ((filAddCat k).comp w wL) ((filAddCat k).comp e.isoZ.hom e.isoZ.inv)) := by
            rw [e.isoZ.hom_inv, (filAddCat k).id_comp, (filAddCat k).comp_id]
      _ = (filAddCat k).comp e.isoZ.hom ((filAddCat k).comp p0 e.isoZ.inv) := by
            rw [show p0 = (filAddCat k).comp e.isoZ.inv ((filAddCat k).comp ((filAddCat k).comp w wL) e.isoZ.hom) from rfl]
            rw [(filAddCat k).comp_assoc e.isoZ.hom, ← (filAddCat k).comp_assoc ((filAddCat k).comp w wL),
                ← (filAddCat k).comp_assoc e.isoZ.inv]
      _ = (filAddCat k).id C := by rw [hp0_eq, (filAddCat k).id_comp, e.isoZ.hom_inv]
  exact ⟨⟨w, wL, hR, hL⟩, by rw [(filAddCat k).id_comp, (filAddCat k).comp_id], hw2, hw3⟩

lemma fil_tr4_octahedral (k : CRing) {X Y Z Cf Cg Cgf : FilCpx k}
    (f : FilHom X Y) (g : FilHom Y Z)
    (if_ : FilHom Y Cf) (pf : FilHom Cf X.shift)
    (ig : FilHom Z Cg) (pg : FilHom Cg Y.shift)
    (igf : FilHom Z Cgf) (pgf : FilHom Cgf X.shift)
    (hf : FilDistinguished k ⟨X, Y, Cf, f, if_, pf⟩)
    (hg : FilDistinguished k ⟨Y, Z, Cg, g, ig, pg⟩)
    (hgf : FilDistinguished k ⟨X, Z, Cgf, FilHom.comp g f, igf, pgf⟩) :
    ∃ (u : FilHom Cf Cgf) (v : FilHom Cgf Cg),
      FilDistinguished k ⟨Cf, Cgf, Cg, u, v, FilHom.comp (FilHom.shift if_) pg⟩ ∧
      FilHom.comp u if_ = FilHom.comp igf g ∧
      FilHom.comp pgf u = pf ∧
      FilHom.comp v igf = ig ∧
      FilHom.comp (FilHom.shift f) pgf = FilHom.comp pg v := by
  induction f using Quot.ind with | _ f =>
  induction g using Quot.ind with | _ g =>
  obtain ⟨eF, _, heF2, heF3⟩ := fil_dist_iso_std f if_ pf hf
  obtain ⟨eG, _, heG2, heG3⟩ := fil_dist_iso_std g ig pg hg
  obtain ⟨eGF, _, heGF2, heGF3⟩ := fil_dist_iso_std (FilChainMap.comp g f) igf pgf hgf
  obtain ⟨u0, v0, hD0, h1, h2, h3, h4⟩ := fil_tr4_std f g
  change (filAddCat k).comp u0 (FilHom.mk (stdConeIn f)) = (filAddCat k).comp (FilHom.mk (stdConeIn (FilChainMap.comp g f))) (FilHom.mk g) at h1
  change (filAddCat k).comp (FilHom.mk (stdConeOut (FilChainMap.comp g f))) u0 = FilHom.mk (stdConeOut f) at h2
  change (filAddCat k).comp v0 (FilHom.mk (stdConeIn (FilChainMap.comp g f))) = FilHom.mk (stdConeIn g) at h3
  change (filAddCat k).comp ((filShiftAuto k).F.map (FilHom.mk f)) (FilHom.mk (stdConeOut (FilChainMap.comp g f))) = (filAddCat k).comp (FilHom.mk (stdConeOut g)) v0 at h4
  have heF2' : (filAddCat k).comp eF.hom (FilHom.mk (stdConeIn f)) = if_ := by
    have := heF2; rw [(filAddCat k).comp_id] at this; exact this
  have heF3' : (filAddCat k).comp pf eF.hom = FilHom.mk (stdConeOut f) := by
    have := heF3; rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp] at this; exact this.symm
  have heG2' : (filAddCat k).comp eG.hom (FilHom.mk (stdConeIn g)) = ig := by
    have := heG2; rw [(filAddCat k).comp_id] at this; exact this
  have heG3' : (filAddCat k).comp pg eG.hom = FilHom.mk (stdConeOut g) := by
    have := heG3; rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp] at this; exact this.symm
  have heGF2' : (filAddCat k).comp eGF.hom (FilHom.mk (stdConeIn (FilChainMap.comp g f))) = igf := by
    have := heGF2; rw [(filAddCat k).comp_id] at this; exact this
  have heGF3' : (filAddCat k).comp pgf eGF.hom = FilHom.mk (stdConeOut (FilChainMap.comp g f)) := by
    have := heGF3; rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp] at this; exact this.symm
  let u := (filAddCat k).comp eGF.hom ((filAddCat k).comp u0 eF.inv)
  let v := (filAddCat k).comp eG.hom ((filAddCat k).comp v0 eGF.inv)
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨A, B, m, ⟨em⟩⟩ := hD0
    refine ⟨A, B, m, ⟨triangleIso_trans em {
      isoX := eF
      isoY := eGF
      isoZ := eG
      comm := ⟨by
          rw [show u = (filAddCat k).comp eGF.hom ((filAddCat k).comp u0 eF.inv) from rfl]
          rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, eF.inv_hom, (filAddCat k).comp_id],
        by
          rw [show v = (filAddCat k).comp eG.hom ((filAddCat k).comp v0 eGF.inv) from rfl]
          rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, eGF.inv_hom, (filAddCat k).comp_id],
        by
                    rw [← (filAddCat k).comp_assoc, ← (filShiftAuto k).F.map_comp, heF2', (filAddCat k).comp_assoc, heG3']⟩ }⟩⟩
  · rw [show u = (filAddCat k).comp eGF.hom ((filAddCat k).comp u0 eF.inv) from rfl]
    calc (filAddCat k).comp ((filAddCat k).comp eGF.hom ((filAddCat k).comp u0 eF.inv)) if_
        = (filAddCat k).comp eGF.hom ((filAddCat k).comp u0 ((filAddCat k).comp eF.inv ((filAddCat k).comp eF.hom (FilHom.mk (stdConeIn f))))) := by
            rw [← heF2', (filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
      _ = (filAddCat k).comp eGF.hom ((filAddCat k).comp u0 (FilHom.mk (stdConeIn f))) := by
            rw [← (filAddCat k).comp_assoc eF.inv, eF.inv_hom, (filAddCat k).id_comp]
      _ = (filAddCat k).comp eGF.hom ((filAddCat k).comp (FilHom.mk (stdConeIn (FilChainMap.comp g f))) (FilHom.mk g)) := by
            rw [h1]
      _ = (filAddCat k).comp igf (FilHom.mk g) := by rw [← (filAddCat k).comp_assoc, heGF2']
  · rw [show u = (filAddCat k).comp eGF.hom ((filAddCat k).comp u0 eF.inv) from rfl]
    calc (filAddCat k).comp pgf ((filAddCat k).comp eGF.hom ((filAddCat k).comp u0 eF.inv))
        = (filAddCat k).comp ((filAddCat k).comp ((filAddCat k).comp pgf eGF.hom) u0) eF.inv := by
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
      _ = (filAddCat k).comp (FilHom.mk (stdConeOut f)) eF.inv := by rw [heGF3', h2]
      _ = (filAddCat k).comp ((filAddCat k).comp pf eF.hom) eF.inv := by rw [← heF3']
      _ = pf := by rw [(filAddCat k).comp_assoc, eF.hom_inv, (filAddCat k).comp_id]
  · rw [show v = (filAddCat k).comp eG.hom ((filAddCat k).comp v0 eGF.inv) from rfl]
    calc (filAddCat k).comp ((filAddCat k).comp eG.hom ((filAddCat k).comp v0 eGF.inv)) igf
        = (filAddCat k).comp eG.hom ((filAddCat k).comp v0 ((filAddCat k).comp eGF.inv
            ((filAddCat k).comp eGF.hom (FilHom.mk (stdConeIn (FilChainMap.comp g f)))))) := by
              rw [← heGF2', (filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
      _ = (filAddCat k).comp eG.hom ((filAddCat k).comp v0 (FilHom.mk (stdConeIn (FilChainMap.comp g f)))) := by
            rw [← (filAddCat k).comp_assoc eGF.inv, eGF.inv_hom, (filAddCat k).id_comp]
      _ = (filAddCat k).comp eG.hom (FilHom.mk (stdConeIn g)) := by rw [h3]
      _ = ig := heG2'
  · rw [show v = (filAddCat k).comp eG.hom ((filAddCat k).comp v0 eGF.inv) from rfl]
    calc (filAddCat k).comp ((filShiftAuto k).F.map (FilHom.mk f)) pgf
        = (filAddCat k).comp ((filAddCat k).comp ((filShiftAuto k).F.map (FilHom.mk f)) ((filAddCat k).comp pgf eGF.hom)) eGF.inv := by
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, eGF.hom_inv, (filAddCat k).comp_id]
      _ = (filAddCat k).comp ((filAddCat k).comp (FilHom.mk (stdConeOut g)) v0) eGF.inv := by rw [heGF3', h4]
      _ = (filAddCat k).comp ((filAddCat k).comp ((filAddCat k).comp pg eG.hom) v0) eGF.inv := by rw [← heG3']
      _ = (filAddCat k).comp pg ((filAddCat k).comp eG.hom ((filAddCat k).comp v0 eGF.inv)) := by
            rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc]

abbrev filTriCat (k : CRing) : TriangulatedCat where
  toAdditiveCat := filAddCat k
  shift := filShiftAuto k
  Distinguished := FilDistinguished k
  tr1_id := fil_tr1_id k
  tr1_iso e h := by
    obtain ⟨X, Y, f, ⟨e0⟩⟩ := h
    exact ⟨X, Y, f, ⟨triangleIso_trans e0 e⟩⟩
  tr1_cone f := by
    induction f using Quot.ind with
    | _ f =>
      exact ⟨stdCone f, FilHom.mk (stdConeIn f), FilHom.mk (stdConeOut f),
             ⟨_, _, f, ⟨triangleIso_refl _⟩⟩⟩
  tr2_rot := fil_tr2_rot k
  tr3_morph := fil_tr3_morph k
  tr4_octahedral := fil_tr4_octahedral k


-- ============================================================================
-- Section 4: Filtered Triangulated Category Structure on FilCpx k (FT1 - FT5)
-- ============================================================================

-- Reindexing FilMat along equal degree lists

def FilMat.eqDeg {k : CRing} {X Y : List Int} (h : X = Y) : FilMat k X Y := by
  subst h
  exact FilMat.id k X

lemma filMat_eqDeg_comp {k : CRing} {X Y Z : List Int} (h1 : X = Y) (h2 : Y = Z) :
    FilMat.comp (FilMat.eqDeg (k := k) h2) (FilMat.eqDeg (k := k) h1) =
      FilMat.eqDeg (k := k) (h1.trans h2) := by
  subst h1; subst h2
  exact filMat_id_comp _

lemma filMat_eqDeg_refl {k : CRing} (X : List Int) :
    FilMat.eqDeg (k := k) (rfl : X = X) = FilMat.id k X := rfl

-- Degree-shifting on FilMat and FilCpx

def FilMat.shiftDeg {k : CRing} {X Y : List Int} (d : Int) (f : FilMat k X Y) :
    FilMat k (X.map (· + d)) (Y.map (· + d)) where
  entry i j := f.entry (Fin.cast (List.length_map ..) i) (Fin.cast (List.length_map ..) j)
  filt i j hlt := by
    apply f.filt
    have hY : (Y.map (· + d))[i] = Y[Fin.cast (List.length_map ..) i] + d :=
      List.getElem_map ..
    have hX : (X.map (· + d))[j] = X[Fin.cast (List.length_map ..) j] + d :=
      List.getElem_map ..
    rw [hY, hX] at hlt
    exact Int.lt_of_add_lt_add_right hlt

lemma filMat_shiftDeg_id {k : CRing} (d : Int) (X : List Int) :
    FilMat.shiftDeg d (FilMat.id k X) = FilMat.id k (X.map (· + d)) := by
  apply filMat_ext; intro i j; rfl

lemma filMat_shiftDeg_zero {k : CRing} (d : Int) (X Y : List Int) :
    FilMat.shiftDeg d (FilMat.zero k X Y) = FilMat.zero k (X.map (· + d)) (Y.map (· + d)) := by
  apply filMat_ext; intro i j; rfl

lemma filMat_shiftDeg_add {k : CRing} {X Y : List Int} (d : Int) (f g : FilMat k X Y) :
    FilMat.shiftDeg d (FilMat.add f g) = FilMat.add (FilMat.shiftDeg d f) (FilMat.shiftDeg d g) := by
  apply filMat_ext; intro i j; rfl

lemma filMat_shiftDeg_neg {k : CRing} {X Y : List Int} (d : Int) (f : FilMat k X Y) :
    FilMat.shiftDeg d (FilMat.neg f) = FilMat.neg (FilMat.shiftDeg d f) := by
  apply filMat_ext; intro i j; rfl

lemma finSum_cast_eq {k : CRing} {m n : Nat} (h : m = n) (f : Fin n → k.Carrier) :
    finSum k (fun i : Fin m => f (Fin.cast h i)) = finSum k f := by
  subst h; rfl

lemma filMat_shiftDeg_comp {k : CRing} {X Y Z : List Int} (d : Int)
    (g : FilMat k Y Z) (f : FilMat k X Y) :
    FilMat.shiftDeg d (FilMat.comp g f) = FilMat.comp (FilMat.shiftDeg d g) (FilMat.shiftDeg d f) := by
  apply filMat_ext; intro i j
  change finSum k (fun r : Fin Y.length =>
      k.mul (g.entry (Fin.cast (List.length_map ..) i) r)
            (f.entry r (Fin.cast (List.length_map ..) j))) =
    finSum k (fun r : Fin (Y.map (· + d)).length =>
      k.mul (g.entry (Fin.cast (List.length_map ..) i) (Fin.cast (List.length_map ..) r))
            (f.entry (Fin.cast (List.length_map ..) r) (Fin.cast (List.length_map ..) j)))
  exact (finSum_cast_eq (List.length_map ..) _).symm

abbrev FilCpx.shiftFil {k : CRing} (d : Int) (X : FilCpx k) : FilCpx k where
  deg := X.deg.map (· + d)
  diff := FilMat.shiftDeg d X.diff
  diff_sq := by rw [← filMat_shiftDeg_comp, X.diff_sq, filMat_shiftDeg_zero]

def FilChainMap.shiftFil {k : CRing} {X Y : FilCpx k} (d : Int) (f : FilChainMap X Y) :
    FilChainMap (X.shiftFil d) (Y.shiftFil d) where
  toMat := FilMat.shiftDeg d f.toMat
  comm := by rw [← filMat_shiftDeg_comp, f.comm, filMat_shiftDeg_comp]

lemma chainHomotopy_shiftFil {k : CRing} {X Y : FilCpx k} (d : Int)
    {f g : FilChainMap X Y} (h : ChainHomotopy f g) :
    ChainHomotopy (f.shiftFil d) (g.shiftFil d) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨FilMat.shiftDeg d s, ?_⟩
  change FilMat.add (FilMat.shiftDeg d f.toMat) (FilMat.neg (FilMat.shiftDeg d g.toMat)) =
    FilMat.add (FilMat.comp (FilMat.shiftDeg d Y.diff) (FilMat.shiftDeg d s))
               (FilMat.comp (FilMat.shiftDeg d s) (FilMat.shiftDeg d X.diff))
  rw [← filMat_shiftDeg_neg, ← filMat_shiftDeg_add, hs,
      filMat_shiftDeg_add, filMat_shiftDeg_comp, filMat_shiftDeg_comp]

def FilHom.shiftFil {k : CRing} {X Y : FilCpx k} (d : Int) :
    FilHom X Y → FilHom (X.shiftFil d) (Y.shiftFil d) :=
  Quot.lift (fun f => FilHom.mk (f.shiftFil d))
    (fun _ _ h => filHom_sound (chainHomotopy_shiftFil d h))

abbrev filShiftFilFunctor (k : CRing) (d : Int) : AdditiveFunctor (filAddCat k) (filAddCat k) where
  obj := FilCpx.shiftFil d
  map := FilHom.shiftFil d
  map_id X := congrArg FilHom.mk (filChainMap_ext (filMat_shiftDeg_id d X.deg))
  map_comp g f := by
    induction g using Quot.ind with | _ g =>
    induction f using Quot.ind with | _ f =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_shiftDeg_comp d g.toMat f.toMat))
  map_add f g := by
    induction f using Quot.ind with | _ f =>
    induction g using Quot.ind with | _ g =>
      exact congrArg FilHom.mk (filChainMap_ext (filMat_shiftDeg_add d f.toMat g.toMat))
  map_zero := congrArg FilHom.mk (filChainMap_ext (filMat_shiftDeg_zero d _ _))

-- Natural iso between shiftFil d1 (shiftFil d2 X) and shiftFil (d1 + d2) X, and shiftFil 0 X ≅ X

lemma list_map_add_add (L : List Int) (d1 d2 : Int) :
    (L.map (· + d2)).map (· + d1) = L.map (· + (d2 + d1)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ih, Int.add_assoc]

lemma list_map_add_zero (L : List Int) : L.map (· + (0 : Int)) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Int.add_zero, ih]

lemma filMat_eqDeg_entry {k : CRing} {X Y : List Int} (h : X = Y)
    (i : Fin Y.length) (j : Fin X.length) :
    (FilMat.eqDeg (k := k) h).entry i j = if i.val = j.val then k.one else k.zero := by
  subst h; rfl

lemma filMat_eqDeg_comp_left {k : CRing} {X Y Z : List Int} (h : Y = Z) (f : FilMat k X Y)
    (i : Fin Z.length) (j : Fin X.length) :
    (FilMat.comp (FilMat.eqDeg (k := k) h) f).entry i j = f.entry (Fin.cast (congrArg List.length h.symm) i) j := by
  subst h
  rw [filMat_eqDeg_refl, filMat_id_comp]
  rfl

lemma filMat_eqDeg_comp_right {k : CRing} {X Y Z : List Int} (h : X = Y) (f : FilMat k Y Z)
    (i : Fin Z.length) (j : Fin X.length) :
    (FilMat.comp f (FilMat.eqDeg (k := k) h)).entry i j = f.entry i (Fin.cast (congrArg List.length h) j) := by
  subst h
  rw [filMat_eqDeg_refl, filMat_comp_id]
  rfl

def filShiftFilAddIso (k : CRing) (d1 d2 : Int) (X : FilCpx k) :
    CatIso (filAddCat k) ((X.shiftFil d2).shiftFil d1) (X.shiftFil (d2 + d1)) where
  hom := FilHom.mk ⟨FilMat.eqDeg (list_map_add_add X.deg d1 d2), by
    apply filMat_ext; intro i j
    rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
    rfl⟩
  inv := FilHom.mk ⟨FilMat.eqDeg (list_map_add_add X.deg d1 d2).symm, by
    apply filMat_ext; intro i j
    rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
    rfl⟩
  hom_inv := congrArg FilHom.mk (filChainMap_ext (by
    change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
    rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl))
  inv_hom := congrArg FilHom.mk (filChainMap_ext (by
    change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
    rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl))

def filShiftFilZeroIso (k : CRing) (X : FilCpx k) :
    CatIso (filAddCat k) (X.shiftFil 0) X where
  hom := FilHom.mk ⟨FilMat.eqDeg (list_map_add_zero X.deg), by
    apply filMat_ext; intro i j
    rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
    rfl⟩
  inv := FilHom.mk ⟨FilMat.eqDeg (list_map_add_zero X.deg).symm, by
    apply filMat_ext; intro i j
    rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
    rfl⟩
  hom_inv := congrArg FilHom.mk (filChainMap_ext (by
    change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
    rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl))
  inv_hom := congrArg FilHom.mk (filChainMap_ext (by
    change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
    rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl))

lemma list_map_cancel (L : List Int) (d1 d2 : Int) (h : d2 + d1 = 0) :
    (L.map (· + d2)).map (· + d1) = L := by
  rw [list_map_add_add, h]
  exact list_map_add_zero L

def filShiftFilCancelIso (k : CRing) (d1 d2 : Int) (h : d2 + d1 = 0) (X : FilCpx k) :
    CatIso (filAddCat k) ((X.shiftFil d2).shiftFil d1) X where
  hom := FilHom.mk ⟨FilMat.eqDeg (list_map_cancel X.deg d1 d2 h), by
    apply filMat_ext; intro i j
    rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
    rfl⟩
  inv := FilHom.mk ⟨FilMat.eqDeg (list_map_cancel X.deg d1 d2 h).symm, by
    apply filMat_ext; intro i j
    rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
    rfl⟩
  hom_inv := congrArg FilHom.mk (filChainMap_ext (by
    change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
    rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl))
  inv_hom := congrArg FilHom.mk (filChainMap_ext (by
    change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
    rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl))

abbrev filShiftFilAuto (k : CRing) : AddAutoEquiv (filAddCat k) where
  F := filShiftFilFunctor k 1
  inv := filShiftFilFunctor k (-1)
  unit :=
    { toTrans :=
        { app := fun X => (filShiftFilCancelIso k (-1) 1 rfl X).inv
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f =>
              apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
              dsimp only [AdditiveFunctor.id, AdditiveFunctor.comp, filShiftFilFunctor] at i j ⊢
              change (FilMat.comp (FilMat.shiftDeg (-1) (FilMat.shiftDeg 1 f.toMat))
                        (FilMat.eqDeg (list_map_cancel _ (-1) 1 rfl).symm)).entry i j =
                     (FilMat.comp (FilMat.eqDeg (list_map_cancel _ (-1) 1 rfl).symm) f.toMat).entry i j
              rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
              rfl }
      invTrans :=
        { app := fun X => (filShiftFilCancelIso k (-1) 1 rfl X).hom
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f =>
              apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
              dsimp only [AdditiveFunctor.id, AdditiveFunctor.comp, filShiftFilFunctor] at i j ⊢
              change (FilMat.comp f.toMat (FilMat.eqDeg (list_map_cancel _ (-1) 1 rfl))).entry i j =
                     (FilMat.comp (FilMat.eqDeg (list_map_cancel _ (-1) 1 rfl))
                        (FilMat.shiftDeg (-1) (FilMat.shiftDeg 1 f.toMat))).entry i j
              rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
              rfl }
      hom_inv := fun X => (filShiftFilCancelIso k (-1) 1 rfl X).inv_hom
      inv_hom := fun X => (filShiftFilCancelIso k (-1) 1 rfl X).hom_inv }
  counit :=
    { toTrans :=
        { app := fun X => (filShiftFilCancelIso k 1 (-1) rfl X).hom
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f =>
              apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
              dsimp only [AdditiveFunctor.id, AdditiveFunctor.comp, filShiftFilFunctor] at i j ⊢
              change (FilMat.comp f.toMat (FilMat.eqDeg (list_map_cancel _ 1 (-1) rfl))).entry i j =
                     (FilMat.comp (FilMat.eqDeg (list_map_cancel _ 1 (-1) rfl))
                        (FilMat.shiftDeg 1 (FilMat.shiftDeg (-1) f.toMat))).entry i j
              rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
              rfl }
      invTrans :=
        { app := fun X => (filShiftFilCancelIso k 1 (-1) rfl X).inv
          naturality := fun f => by
            induction f using Quot.ind with
            | _ f =>
              apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
              dsimp only [AdditiveFunctor.id, AdditiveFunctor.comp, filShiftFilFunctor] at i j ⊢
              change (FilMat.comp (FilMat.shiftDeg 1 (FilMat.shiftDeg (-1) f.toMat))
                        (FilMat.eqDeg (list_map_cancel _ 1 (-1) rfl).symm)).entry i j =
                     (FilMat.comp (FilMat.eqDeg (list_map_cancel _ 1 (-1) rfl).symm) f.toMat).entry i j
              rw [filMat_eqDeg_comp_right, filMat_eqDeg_comp_left]
              rfl }
      hom_inv := fun X => (filShiftFilCancelIso k 1 (-1) rfl X).hom_inv
      inv_hom := fun X => (filShiftFilCancelIso k 1 (-1) rfl X).inv_hom }

-- s commutes with Sigma on the nose

def filSCommShift (k : CRing) :
    NatIso (AdditiveFunctor.comp (filShiftFilAuto k).F (filShiftAuto k).F)
           (AdditiveFunctor.comp (filShiftAuto k).F (filShiftFilAuto k).F) where
  toTrans :=
    { app := fun X => FilHom.mk ⟨FilMat.id k (X.deg.map (· + 1)), by
        change FilMat.comp (FilMat.neg (FilMat.shiftDeg 1 X.diff)) (FilMat.id k _) =
               FilMat.comp (FilMat.id k _) (FilMat.shiftDeg 1 (FilMat.neg X.diff))
        rw [filMat_comp_id, filMat_id_comp, filMat_shiftDeg_neg]⟩
      naturality := fun f => by
        induction f using Quot.ind with
        | _ f => exact congrArg FilHom.mk (filChainMap_ext (by
            change FilMat.comp (FilMat.shiftDeg 1 f.toMat) (FilMat.id k _) =
                   FilMat.comp (FilMat.id k _) (FilMat.shiftDeg 1 f.toMat)
            rw [filMat_comp_id, filMat_id_comp])) }
  invTrans :=
    { app := fun X => FilHom.mk ⟨FilMat.id k (X.deg.map (· + 1)), by
        change FilMat.comp (FilMat.shiftDeg 1 (FilMat.neg X.diff)) (FilMat.id k _) =
               FilMat.comp (FilMat.id k _) (FilMat.neg (FilMat.shiftDeg 1 X.diff))
        rw [filMat_comp_id, filMat_id_comp, filMat_shiftDeg_neg]⟩
      naturality := fun f => by
        induction f using Quot.ind with
        | _ f => exact congrArg FilHom.mk (filChainMap_ext (by
            change FilMat.comp (FilMat.shiftDeg 1 f.toMat) (FilMat.id k _) =
                   FilMat.comp (FilMat.id k _) (FilMat.shiftDeg 1 f.toMat)
            rw [filMat_comp_id, filMat_id_comp])) }
  hom_inv := fun X => congrArg FilHom.mk (filChainMap_ext (filMat_id_comp _))
  inv_hom := fun X => congrArg FilHom.mk (filChainMap_ext (filMat_id_comp _))

-- s preserves distinguished triangles

lemma fil_s_dist (k : CRing) (T : Triangle (filAddCat k) (filShiftAuto k).F)
    (hT : FilDistinguished k T) :
    FilDistinguished k
      ⟨(filShiftFilAuto k).F.obj T.X, (filShiftFilAuto k).F.obj T.Y, (filShiftFilAuto k).F.obj T.Z,
       (filShiftFilAuto k).F.map T.f, (filShiftFilAuto k).F.map T.g,
       (filAddCat k).comp ((filSCommShift k).toTrans.app T.X) ((filShiftFilAuto k).F.map T.h)⟩ := by
  obtain ⟨X, Y, f, ⟨e⟩⟩ := hT
  refine ⟨X.shiftFil 1, Y.shiftFil 1, f.shiftFil 1, ⟨?_⟩⟩
  have hApp : X.deg.map (· + 1) ++ Y.deg.map (· + 1) = (X.deg ++ Y.deg).map (· + 1) :=
    (List.map_append ..).symm
  have hInl : FilMat.comp (FilMat.eqDeg hApp) (FilMat.inl k (X.deg.map (· + 1)) (Y.deg.map (· + 1))) =
      FilMat.shiftDeg 1 (FilMat.inl k X.deg Y.deg) := by
    apply filMat_ext; intro a b; rw [filMat_eqDeg_comp_left]; rfl
  have hInr : FilMat.comp (FilMat.eqDeg hApp) (FilMat.inr k (X.deg.map (· + 1)) (Y.deg.map (· + 1))) =
      FilMat.shiftDeg 1 (FilMat.inr k X.deg Y.deg) := by
    apply filMat_ext; intro a b; rw [filMat_eqDeg_comp_left]
    change (if a.val = (X.deg.map (· + 1)).length + b.val then k.one else k.zero) =
           (if a.val = X.deg.length + b.val then k.one else k.zero)
    exact congrArg (fun n => if a.val = n + b.val then k.one else k.zero) (List.length_map ..)
  have hFst : FilMat.comp (FilMat.fst k (X.deg.map (· + 1)) (Y.deg.map (· + 1))) (FilMat.eqDeg hApp.symm) =
      FilMat.shiftDeg 1 (FilMat.fst k X.deg Y.deg) := by
    apply filMat_ext; intro a b; rw [filMat_eqDeg_comp_right]; rfl
  have hSnd : FilMat.comp (FilMat.snd k (X.deg.map (· + 1)) (Y.deg.map (· + 1))) (FilMat.eqDeg hApp.symm) =
      FilMat.shiftDeg 1 (FilMat.snd k X.deg Y.deg) := by
    apply filMat_ext; intro a b; rw [filMat_eqDeg_comp_right]
    change (if (X.deg.map (· + 1)).length + a.val = b.val then k.one else k.zero) =
           (if X.deg.length + a.val = b.val then k.one else k.zero)
    exact congrArg (fun n => if n + a.val = b.val then k.one else k.zero) (List.length_map ..)
  have hBlock : ((stdCone f).shiftFil 1).diff =
      FilMat.comp (FilMat.eqDeg hApp)
        (FilMat.comp (stdCone (f.shiftFil 1)).diff (FilMat.eqDeg hApp.symm)) := by
    change FilMat.shiftDeg 1 (blockMat (FilMat.neg X.diff) (FilMat.zero k Y.deg X.deg) f.toMat Y.diff) =
           FilMat.comp (FilMat.eqDeg hApp)
             (FilMat.comp (blockMat (FilMat.neg (FilMat.shiftDeg 1 X.diff))
               (FilMat.zero k (Y.deg.map (· + 1)) (X.deg.map (· + 1)))
               (FilMat.shiftDeg 1 f.toMat) (FilMat.shiftDeg 1 Y.diff)) (FilMat.eqDeg hApp.symm))
    unfold blockMat
    simp only [filMat_shiftDeg_add, filMat_shiftDeg_comp, filMat_shiftDeg_neg, filMat_shiftDeg_zero,
               ← hInl, ← hInr, ← hFst, ← hSnd,
               filMat_comp_add, filMat_add_comp, filMat_comp_assoc]
  let hConeIso : CatIso (filAddCat k) (stdCone (f.shiftFil 1)) ((stdCone f).shiftFil 1) :=
    { hom := FilHom.mk ⟨FilMat.eqDeg hApp, by
        rw [hBlock, filMat_comp_assoc, filMat_comp_assoc, filMat_eqDeg_comp, filMat_eqDeg_refl,
            filMat_comp_id]⟩
      inv := FilHom.mk ⟨FilMat.eqDeg hApp.symm, by
        rw [hBlock, ← filMat_comp_assoc, filMat_eqDeg_comp, filMat_eqDeg_refl, filMat_id_comp]⟩
      hom_inv := congrArg FilHom.mk (filChainMap_ext (by
        change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
        rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl))
      inv_hom := congrArg FilHom.mk (filChainMap_ext (by
        change FilMat.comp (FilMat.eqDeg _) (FilMat.eqDeg _) = _
        rw [filMat_eqDeg_comp, filMat_eqDeg_refl]; rfl)) }
  have hStdToS : TriangleIso (stdTriangle (f.shiftFil 1))
      ⟨X.shiftFil 1, Y.shiftFil 1, (stdCone f).shiftFil 1,
       FilHom.mk (f.shiftFil 1), FilHom.mk ((stdConeIn f).shiftFil 1),
       (filAddCat k).comp ((filSCommShift k).toTrans.app X) (FilHom.mk ((stdConeOut f).shiftFil 1))⟩ :=
    { isoX := catIso_refl (filAddCat k) (X.shiftFil 1)
      isoY := catIso_refl (filAddCat k) (Y.shiftFil 1)
      isoZ := hConeIso
      comm := ⟨by
          change (filAddCat k).comp ((filAddCat k).id _) (FilHom.mk (f.shiftFil 1)) =
                 (filAddCat k).comp (FilHom.mk (f.shiftFil 1)) ((filAddCat k).id _)
          rw [(filAddCat k).id_comp, (filAddCat k).comp_id],
        by
          change (filAddCat k).comp hConeIso.hom (FilHom.mk (stdConeIn (f.shiftFil 1))) =
                 (filAddCat k).comp (FilHom.mk ((stdConeIn f).shiftFil 1)) ((filAddCat k).id _)
          rw [(filAddCat k).comp_id]
          change FilHom.mk _ = FilHom.mk _
          apply congrArg FilHom.mk; apply filChainMap_ext; exact hInr,
        by
          change (filAddCat k).comp ((filShiftAuto k).F.map ((filAddCat k).id _))
                   (FilHom.mk (stdConeOut (f.shiftFil 1))) =
                 (filAddCat k).comp ((filAddCat k).comp ((filSCommShift k).toTrans.app X)
                   (FilHom.mk ((stdConeOut f).shiftFil 1))) hConeIso.hom
          rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp]
          change FilHom.mk _ = FilHom.mk _
          apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro a b
          change (FilMat.fst k (X.deg.map (· + 1)) (Y.deg.map (· + 1))).entry a b =
                 (FilMat.comp (FilMat.comp (FilMat.id k _) (FilMat.shiftDeg 1 (FilMat.fst k X.deg Y.deg)))
                   (FilMat.eqDeg hApp)).entry a b
          rw [filMat_id_comp, filMat_eqDeg_comp_right]
          rfl⟩ }
  let midT : Triangle (filAddCat k) (filShiftAuto k).F :=
      ⟨X.shiftFil 1, Y.shiftFil 1, (stdCone f).shiftFil 1,
       FilHom.mk (f.shiftFil 1), FilHom.mk ((stdConeIn f).shiftFil 1),
       (filAddCat k).comp ((filSCommShift k).toTrans.app X) (FilHom.mk ((stdConeOut f).shiftFil 1))⟩
  let tgtT : Triangle (filAddCat k) (filShiftAuto k).F :=
      ⟨(filShiftFilAuto k).F.obj T.X, (filShiftFilAuto k).F.obj T.Y, (filShiftFilAuto k).F.obj T.Z,
       (filShiftFilAuto k).F.map T.f, (filShiftFilAuto k).F.map T.g,
       (filAddCat k).comp ((filSCommShift k).toTrans.app T.X) ((filShiftFilAuto k).F.map T.h)⟩
  have hSToT : TriangleIso midT tgtT :=
    { isoX := catIso_map (filShiftFilAuto k).F e.isoX
      isoY := catIso_map (filShiftFilAuto k).F e.isoY
      isoZ := catIso_map (filShiftFilAuto k).F e.isoZ
      comm := by
        rcases e.comm with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · change (filAddCat k).comp ((filShiftFilAuto k).F.map e.isoY.hom) ((filShiftFilAuto k).F.map (stdTriangle f).f) =
                 (filAddCat k).comp ((filShiftFilAuto k).F.map T.f) ((filShiftFilAuto k).F.map e.isoX.hom)
          rw [← (filShiftFilAuto k).F.map_comp, ← (filShiftFilAuto k).F.map_comp]
          exact congrArg (filShiftFilAuto k).F.map h1
        · change (filAddCat k).comp ((filShiftFilAuto k).F.map e.isoZ.hom) ((filShiftFilAuto k).F.map (stdTriangle f).g) =
                 (filAddCat k).comp ((filShiftFilAuto k).F.map T.g) ((filShiftFilAuto k).F.map e.isoY.hom)
          rw [← (filShiftFilAuto k).F.map_comp, ← (filShiftFilAuto k).F.map_comp]
          exact congrArg (filShiftFilAuto k).F.map h2
        · let cX : (filAddCat k).Hom ((X.shift).shiftFil 1) ((X.shiftFil 1).shift) := (filSCommShift k).toTrans.app X
          let cTX : (filAddCat k).Hom ((T.X.shift).shiftFil 1) ((T.X.shiftFil 1).shift) := (filSCommShift k).toTrans.app T.X
          change (filAddCat k).comp ((filShiftAuto k).F.map ((filShiftFilAuto k).F.map e.isoX.hom))
                   ((filAddCat k).comp cX ((filShiftFilAuto k).F.map (stdTriangle f).h)) =
                 (filAddCat k).comp ((filAddCat k).comp cTX
                   ((filShiftFilAuto k).F.map T.h)) ((filShiftFilAuto k).F.map e.isoZ.hom)
          have hnat : (filAddCat k).comp ((filShiftAuto k).F.map ((filShiftFilAuto k).F.map e.isoX.hom)) cX =
                      (filAddCat k).comp cTX ((filShiftFilAuto k).F.map ((filShiftAuto k).F.map e.isoX.hom)) :=
            (filSCommShift k).toTrans.naturality e.isoX.hom
          rw [← (filAddCat k).comp_assoc, hnat, (filAddCat k).comp_assoc,
              ← (filShiftFilAuto k).F.map_comp, h3, (filShiftFilAuto k).F.map_comp,
              ← (filAddCat k).comp_assoc] }
  exact triangleIso_trans hStdToS hSToT

-- Canonical natural transformation alpha : Id -> s

def FilMat.alphaMat (k : CRing) (X : List Int) : FilMat k X (X.map (· + 1)) where
  entry i j := if i.val = j.val then k.one else k.zero
  filt i j hlt := by
    have hne : i.val ≠ j.val := by
      intro heq
      have hget : (X.map (· + 1))[i] = X[j] + 1 := by
        have h1 : (X.map (· + 1))[i] = X[Fin.cast (List.length_map ..) i] + 1 :=
          List.getElem_map ..
        exact h1.trans (congrArg (fun idx : Fin X.length => X[idx] + 1) (Fin.ext heq))
      rw [hget] at hlt
      have hgt : X[j] < X[j] + 1 := Int.lt_add_one_iff.mpr (Int.le_refl _)
      exact Int.lt_asymm hlt hgt
    simp [hne]

lemma filMat_alphaMat_nat {k : CRing} {X Y : List Int} (f : FilMat k X Y) :
    FilMat.comp (FilMat.shiftDeg 1 f) (FilMat.alphaMat k X) =
      FilMat.comp (FilMat.alphaMat k Y) f := by
  apply filMat_ext; intro i j
  change finSum k (fun r : Fin (X.map (· + 1)).length =>
      k.mul (f.entry (Fin.cast (List.length_map ..) i) (Fin.cast (List.length_map ..) r))
            (if r.val = j.val then k.one else k.zero)) =
    finSum k (fun r : Fin Y.length =>
      k.mul (if i.val = r.val then k.one else k.zero) (f.entry r j))
  rw [finSum_single k (Fin.cast (List.length_map ..).symm j) _ (fun r hr => by
    have hne : r.val ≠ j.val := fun heq => hr (Fin.ext heq)
    simp [hne, cring_mul_zero])]
  rw [finSum_single k (Fin.cast (List.length_map ..) i) _ (fun r hr => by
    have hne : i.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
    simp [hne, cring_zero_mul])]
  simp only [Fin.val_cast, ite_true, cring_mul_one, k.one_mul]
  rfl

def filAlpha (k : CRing) : NatTrans (AdditiveFunctor.id (filAddCat k)) (filShiftFilAuto k).F where
  app X := FilHom.mk ⟨FilMat.alphaMat k X.deg, filMat_alphaMat_nat X.diff⟩
  naturality f := by
    induction f using Quot.ind with
    | _ f => exact congrArg FilHom.mk (filChainMap_ext (filMat_alphaMat_nat f.toMat))

-- Subcategories geZero and leZero

def filGeZero (k : CRing) (X : FilCpx k) : Prop :=
  ∃ Y : FilCpx k, (∀ i : Fin Y.deg.length, (0 : Int) ≤ Y.deg[i]) ∧ Nonempty (CatIso (filAddCat k) X Y)

def filLeZero (k : CRing) (X : FilCpx k) : Prop :=
  ∃ Y : FilCpx k, (∀ i : Fin Y.deg.length, Y.deg[i] ≤ (0 : Int)) ∧ Nonempty (CatIso (filAddCat k) X Y)

lemma filGeZero_shiftFil_ge1 {k : CRing} {X : FilCpx k} (h : filGeZero k (X.shiftFil (-1))) :
    ∃ Y : FilCpx k, (∀ i : Fin Y.deg.length, (1 : Int) ≤ Y.deg[i]) ∧ Nonempty (CatIso (filAddCat k) X Y) := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := h
  refine ⟨Y.shiftFil 1, fun i => ?_,
    ⟨catIso_trans (catIso_symm (filShiftFilCancelIso k 1 (-1) rfl X)) (catIso_map (filShiftFilFunctor k 1) e)⟩⟩
  have hget : (Y.deg.map (· + 1))[i] = Y.deg[Fin.cast (List.length_map ..) i] + 1 :=
    List.getElem_map ..
  rw [hget]
  have h0 := hY (Fin.cast (List.length_map ..) i)
  have h1 : (0 : Int) + 1 ≤ Y.deg[Fin.cast (List.length_map ..) i] + 1 :=
    Int.add_le_add_right h0 1
  exact h1

-- FT2: Exhaustiveness via listMaxAbs

def listMaxAbs : List Int → Nat
  | [] => 0
  | x :: xs => max x.natAbs (listMaxAbs xs)

lemma int_le_of_natAbs_le (x : Int) (m : Nat) (h : x.natAbs ≤ m) :
    -(m : Int) ≤ x ∧ x ≤ (m : Int) := by
  cases x with
  | ofNat n =>
    have hn : n ≤ m := h
    constructor
    · exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m)) (Int.natCast_nonneg n)
    · exact Int.ofNat_le.mpr hn
  | negSucc n =>
    have hn : n + 1 ≤ m := h
    constructor
    · exact Int.neg_le_neg (Int.ofNat_le.mpr hn)
    · exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg m)

lemma listMaxAbs_bound : ∀ (L : List Int) (i : Fin L.length),
    -(listMaxAbs L : Int) ≤ L[i] ∧ L[i] ≤ (listMaxAbs L : Int)
  | [], i => Fin.elim0 i
  | x :: xs, ⟨0, _⟩ => int_le_of_natAbs_le x _ (Nat.le_max_left _ _)
  | x :: xs, ⟨n + 1, hlt⟩ => by
    have hlt' : n < xs.length := Nat.lt_of_succ_lt_succ hlt
    have ih := listMaxAbs_bound xs ⟨n, hlt'⟩
    have hle : (listMaxAbs xs : Int) ≤ (listMaxAbs (x :: xs) : Int) :=
      Int.ofNat_le.mpr (Nat.le_max_right _ _)
    exact ⟨Int.le_trans (Int.neg_le_neg hle) ih.1, Int.le_trans ih.2 hle⟩

lemma filShiftFil_iterNat_iso (k : CRing) :
    ∀ (n : Nat) (X : FilCpx k),
      Nonempty (CatIso (filAddCat k) (((filShiftFilAuto k).iterNat n).obj X) (X.shiftFil (n : Int)))
  | 0, X => ⟨catIso_symm (filShiftFilZeroIso k X)⟩
  | n + 1, X => by
    obtain ⟨e⟩ := filShiftFil_iterNat_iso k n X
    have e1 := catIso_map (filShiftFilFunctor k 1) e
    have e2 := filShiftFilAddIso k 1 (n : Int) X
    have heq : (n : Int) + 1 = ((n + 1 : Nat) : Int) := rfl
    exact ⟨catIso_trans e1 (heq ▸ e2)⟩

lemma filShiftFil_iterInvNat_iso (k : CRing) :
    ∀ (n : Nat) (X : FilCpx k),
      Nonempty (CatIso (filAddCat k) (((filShiftFilAuto k).iterInvNat n).obj X) (X.shiftFil (-(n : Int))))
  | 0, X => ⟨catIso_symm (filShiftFilZeroIso k X)⟩
  | n + 1, X => by
    obtain ⟨e⟩ := filShiftFil_iterInvNat_iso k n X
    have e1 := catIso_map (filShiftFilFunctor k (-1)) e
    have e2 := filShiftFilAddIso k (-1) (-(n : Int)) X
    have heq : -(n : Int) + (-1 : Int) = -((n + 1 : Nat) : Int) := by
      rw [Int.natCast_succ, Int.neg_add]
    exact ⟨catIso_trans e1 (heq ▸ e2)⟩

-- FT4: Partition permutation for truncation X_ge1 -> X -> X_le0 -> Sigma X_ge1

def splitGe1 (L : List Int) : List Int := L.filter (fun z => decide (1 ≤ z))
def splitLe0 (L : List Int) : List Int := L.filter (fun z => decide (¬ (1 ≤ z)))

lemma splitGe1_all (L : List Int) (i : Fin (splitGe1 L).length) : (1 : Int) ≤ (splitGe1 L)[i] :=
  of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2

lemma splitLe0_all (L : List Int) (i : Fin (splitLe0 L).length) : (splitLe0 L)[i] ≤ (0 : Int) :=
  Int.le_of_lt_add_one (Int.not_le.mp (of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2))

lemma split_len : ∀ (L : List Int), L.length = (splitLe0 L ++ splitGe1 L).length
  | [] => rfl
  | x :: xs => by
    have ih := split_len xs
    dsimp only [splitLe0, splitGe1] at ih ⊢
    rcases Decidable.em (1 ≤ x) with hx | hx
    · have h1 : decide (1 ≤ x) = true := decide_eq_true hx
      have h2 : decide (¬ (1 ≤ x)) = false := decide_eq_false (fun h => h hx)
      simp only [List.length_cons, List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_append] at ih ⊢
      rw [ih, Nat.add_assoc]
    · have h1 : decide (1 ≤ x) = false := decide_eq_false hx
      have h2 : decide (¬ (1 ≤ x)) = true := decide_eq_true hx
      simp only [List.length_cons, List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_append] at ih ⊢
      rw [ih, Nat.add_right_comm]

-- Constructive bijection between L and splitLe0 L ++ splitGe1 L preserving values

def splitPerm_cast {L A B : List Int} (h : A = B)
    (res : { e : Equiv (Fin L.length) (Fin B.length) // ∀ i : Fin L.length, B[e i] = L[i] }) :
    { e : Equiv (Fin L.length) (Fin A.length) // ∀ i : Fin L.length, A[e i] = L[i] } :=
  h ▸ res

def splitPerm : ∀ (L : List Int),
    { e : Equiv (Fin L.length) (Fin (splitLe0 L ++ splitGe1 L).length) //
      ∀ i : Fin L.length, (splitLe0 L ++ splitGe1 L)[e i] = L[i] }
  | [] => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | x :: xs => by
    obtain ⟨e, he⟩ := splitPerm xs
    cases h1 : decide (1 ≤ x) with
    | true =>
      have hx : 1 ≤ x := of_decide_eq_true h1
      have h2 : decide (¬ (1 ≤ x)) = false := decide_eq_false (fun h => h hx)
      have hL : splitLe0 (x :: xs) ++ splitGe1 (x :: xs) = splitLe0 xs ++ (x :: splitGe1 xs) := by
        dsimp only [splitLe0, splitGe1]
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte]
      let p := (splitLe0 xs).length
      have hp_lt : p < (splitLe0 xs ++ (x :: splitGe1 xs)).length := by
        rw [List.length_append, List.length_cons]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
      have hp_le_old : p ≤ (splitLe0 xs ++ splitGe1 xs).length := by
        rw [List.length_append]; exact Nat.le_add_right _ _
      have hp_le_new : p ≤ (splitLe0 xs ++ (x :: splitGe1 xs)).length := Nat.le_of_lt hp_lt
      have hlen_eq : (splitLe0 xs ++ (x :: splitGe1 xs)).length = (splitLe0 xs ++ splitGe1 xs).length + 1 := by
        rw [List.length_append, List.length_append, List.length_cons, Nat.add_assoc]
      let toF : Fin (x :: xs).length → Fin (splitLe0 xs ++ (x :: splitGe1 xs)).length := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨p, hp_lt⟩
        | ⟨v + 1, hv⟩ =>
          let j := e ⟨v, Nat.lt_of_succ_lt_succ hv⟩
          if hj : j.val < p then
            ⟨j.val, Nat.lt_of_lt_of_le hj hp_le_new⟩
          else
            ⟨j.val + 1, hlen_eq.symm ▸ Nat.add_lt_add_right j.isLt 1⟩
      let invF : Fin (splitLe0 xs ++ (x :: splitGe1 xs)).length → Fin (x :: xs).length := fun k =>
        if hk1 : k.val < p then
          let idx : Fin (splitLe0 xs ++ splitGe1 xs).length := ⟨k.val, Nat.lt_of_lt_of_le hk1 hp_le_old⟩
          ⟨(e.symm idx).val + 1, Nat.add_lt_add_right (e.symm idx).isLt 1⟩
        else if hk2 : k.val = p then
          ⟨0, Nat.zero_lt_succ _⟩
        else
          have hgt : p < k.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hk1) (Ne.symm hk2)
          have hpos : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le p) hgt
          have hklt : k.val < (splitLe0 xs ++ splitGe1 xs).length + 1 := hlen_eq ▸ k.isLt
          let idx : Fin (splitLe0 xs ++ splitGe1 xs).length := ⟨k.val - 1, Nat.sub_lt_right_of_lt_add hpos hklt⟩
          ⟨(e.symm idx).val + 1, Nat.add_lt_add_right (e.symm idx).isLt 1⟩
      have hLeft : Function.LeftInverse invF toF := by
        intro i
        cases i with
        | mk v hv =>
          cases v with
          | zero =>
            dsimp only [toF, invF]
            have hnl : ¬ (p < p) := Nat.lt_irrefl p
            simp only [hnl, ↓reduceDIte]
          | succ v' =>
            dsimp only [toF]
            rcases Decidable.em ((e ⟨v', Nat.lt_of_succ_lt_succ hv⟩).val < p) with hlt | hlt
            · simp only [hlt, ↓reduceDIte, invF]
              apply Fin.ext; dsimp only
              have hidx : (⟨(e ⟨v', Nat.lt_of_succ_lt_succ hv⟩).val, Nat.lt_of_lt_of_le hlt hp_le_old⟩ :
                  Fin (splitLe0 xs ++ splitGe1 xs).length) = e ⟨v', Nat.lt_of_succ_lt_succ hv⟩ := Fin.ext rfl
              rw [hidx, e.symm_apply_apply]
            · simp only [hlt, ↓reduceDIte, invF]
              have hge : p ≤ (e ⟨v', Nat.lt_of_succ_lt_succ hv⟩).val := Nat.not_lt.mp hlt
              have hnl : ¬ ((e ⟨v', Nat.lt_of_succ_lt_succ hv⟩).val + 1 < p) :=
                Nat.not_lt.mpr (Nat.le_trans hge (Nat.le_succ _))
              have hne : (e ⟨v', Nat.lt_of_succ_lt_succ hv⟩).val + 1 ≠ p := Nat.ne_of_gt (Nat.lt_succ_of_le hge)
              simp only [hnl, hne, ↓reduceDIte]
              apply Fin.ext; dsimp only
              have hidx : (⟨(e ⟨v', Nat.lt_of_succ_lt_succ hv⟩).val + 1 - 1,
                  by rw [Nat.add_sub_cancel]; exact (e ⟨v', Nat.lt_of_succ_lt_succ hv⟩).isLt⟩ :
                  Fin (splitLe0 xs ++ splitGe1 xs).length) = e ⟨v', Nat.lt_of_succ_lt_succ hv⟩ :=
                Fin.ext (Nat.add_sub_cancel _ 1)
              rw [hidx, e.symm_apply_apply]
      have hRight : Function.RightInverse invF toF := by
        intro m
        dsimp only [invF]
        rcases Decidable.em (m.val < p) with hlt | hlt
        · simp only [hlt, ↓reduceDIte, toF]
          have happ := e.apply_symm_apply ⟨m.val, Nat.lt_of_lt_of_le hlt hp_le_old⟩
          have hval : (e (e.symm ⟨m.val, Nat.lt_of_lt_of_le hlt hp_le_old⟩)).val = m.val := congrArg Fin.val happ
          simp only [hval, hlt, ↓reduceDIte]
        · rcases Decidable.em (m.val = p) with heq | heq
          · simp only [heq, Nat.lt_irrefl, ↓reduceDIte, toF]
            exact Fin.ext heq.symm
          · simp only [hlt, heq, ↓reduceDIte, toF]
            have hgt : p < m.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq)
            have hge : p ≤ m.val - 1 := Nat.le_sub_one_of_lt hgt
            have hpos : 0 < m.val := Nat.lt_of_le_of_lt (Nat.zero_le p) hgt
            have hsub : m.val - 1 < (splitLe0 xs ++ splitGe1 xs).length :=
              Nat.sub_lt_right_of_lt_add hpos (hlen_eq ▸ m.isLt)
            have happ := e.apply_symm_apply ⟨m.val - 1, hsub⟩
            have hval : (e (e.symm ⟨m.val - 1, hsub⟩)).val = m.val - 1 := congrArg Fin.val happ
            have hnl2 : ¬ (m.val - 1 < p) := Nat.not_lt.mpr hge
            simp only [hval, hnl2, ↓reduceDIte]
            apply Fin.ext; dsimp only
            exact Nat.sub_add_cancel hpos
      have hVal : ∀ i : Fin (x :: xs).length,
          (splitLe0 xs ++ (x :: splitGe1 xs))[toF i] = (x :: xs)[i] := by
        intro i
        cases i with
        | mk v hv =>
          cases v with
          | zero =>
            dsimp only [toF]
            change (splitLe0 xs ++ (x :: splitGe1 xs))[p] = x
            rw [List.getElem_append_right (Nat.le_refl p)]
            change (x :: splitGe1 xs)[p - p] = x
            simp only [Nat.sub_self, List.getElem_cons_zero]
          | succ v' =>
            have hv' : v' < xs.length := Nat.lt_of_succ_lt_succ hv
            dsimp only [toF]
            have hjval : (splitLe0 xs ++ splitGe1 xs)[(e ⟨v', hv'⟩).val] = xs[v'] := he ⟨v', hv'⟩
            rcases Decidable.em ((e ⟨v', hv'⟩).val < p) with hlt | hlt
            · simp only [hlt, ↓reduceDIte]
              change (splitLe0 xs ++ (x :: splitGe1 xs))[(e ⟨v', hv'⟩).val] = xs[v']
              rw [List.getElem_append_left hlt]
              have hL1 : (splitLe0 xs ++ splitGe1 xs)[(e ⟨v', hv'⟩).val] = (splitLe0 xs)[(e ⟨v', hv'⟩).val] :=
                List.getElem_append_left hlt
              exact hL1.symm.trans hjval
            · simp only [hlt, ↓reduceDIte]
              have hge : p ≤ (e ⟨v', hv'⟩).val := Nat.not_lt.mp hlt
              change (splitLe0 xs ++ (x :: splitGe1 xs))[(e ⟨v', hv'⟩).val + 1] = xs[v']
              rw [List.getElem_append_right (Nat.le_trans hge (Nat.le_succ _))]
              have hsub : (e ⟨v', hv'⟩).val + 1 - p = ((e ⟨v', hv'⟩).val - p) + 1 := Nat.succ_sub hge
              have hidx1 : (e ⟨v', hv'⟩).val - p < (splitGe1 xs).length :=
                Nat.sub_lt_left_of_lt_add hge (by rw [← List.length_append]; exact (e ⟨v', hv'⟩).isLt)
              have hidx2 : (e ⟨v', hv'⟩).val + 1 - p < (x :: splitGe1 xs).length := by
                rw [hsub, List.length_cons]; exact Nat.add_lt_add_right hidx1 1
              change (x :: splitGe1 xs)[(e ⟨v', hv'⟩).val + 1 - p]'hidx2 = xs[v']
              simp only [hsub, List.getElem_cons_succ]
              have hL2 : (splitLe0 xs ++ splitGe1 xs)[(e ⟨v', hv'⟩).val] = (splitGe1 xs)[(e ⟨v', hv'⟩).val - p]'hidx1 :=
                List.getElem_append_right hge
              exact hL2.symm.trans hjval
      exact splitPerm_cast hL ⟨⟨toF, invF, hLeft, hRight⟩, hVal⟩
    | false =>
      have hx : ¬ (1 ≤ x) := of_decide_eq_false h1
      have h2 : decide (¬ (1 ≤ x)) = true := decide_eq_true hx
      have hL : splitLe0 (x :: xs) ++ splitGe1 (x :: xs) = x :: (splitLe0 xs ++ splitGe1 xs) := by
        dsimp only [splitLe0, splitGe1]
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      let toF : Fin (x :: xs).length → Fin (x :: (splitLe0 xs ++ splitGe1 xs)).length := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨v + 1, hv⟩ => ⟨(e ⟨v, Nat.lt_of_succ_lt_succ hv⟩).val + 1,
            Nat.add_lt_add_right (e ⟨v, Nat.lt_of_succ_lt_succ hv⟩).isLt 1⟩
      let invF : Fin (x :: (splitLe0 xs ++ splitGe1 xs)).length → Fin (x :: xs).length := fun m =>
        match m with
        | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
        | ⟨v + 1, hv⟩ => ⟨(e.symm ⟨v, Nat.lt_of_succ_lt_succ hv⟩).val + 1,
            Nat.add_lt_add_right (e.symm ⟨v, Nat.lt_of_succ_lt_succ hv⟩).isLt 1⟩
      have hLeft : Function.LeftInverse invF toF := by
        intro i; cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' =>
            apply Fin.ext; dsimp only [toF, invF]
            exact congrArg (· + 1) (congrArg Fin.val (e.symm_apply_apply ⟨v', Nat.lt_of_succ_lt_succ hv⟩))
      have hRight : Function.RightInverse invF toF := by
        intro m; cases m with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' =>
            apply Fin.ext; dsimp only [toF, invF]
            exact congrArg (· + 1) (congrArg Fin.val (e.apply_symm_apply ⟨v', Nat.lt_of_succ_lt_succ hv⟩))
      have hVal : ∀ i : Fin (x :: xs).length,
          (x :: (splitLe0 xs ++ splitGe1 xs))[toF i] = (x :: xs)[i] := by
        intro i; cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' => exact he ⟨v', Nat.lt_of_succ_lt_succ hv⟩
      exact splitPerm_cast hL ⟨⟨toF, invF, hLeft, hRight⟩, hVal⟩

-- Permutation FilMat from an Equiv preserving degrees

def FilMat.perm {k : CRing} {X Y : List Int}
    (e : Equiv (Fin X.length) (Fin Y.length))
    (he : ∀ i : Fin X.length, Y[e i] = X[i]) : FilMat k X Y where
  entry i j := if i = e j then k.one else k.zero
  filt i j hlt := by
    have hne : i ≠ e j := by
      intro h
      rw [h, he j] at hlt
      exact Int.lt_irrefl _ hlt
    simp [hne]

lemma filMat_perm_comp_symm {k : CRing} {X Y : List Int}
    (e : Equiv (Fin X.length) (Fin Y.length))
    (he : ∀ i : Fin X.length, Y[e i] = X[i])
    (hes : ∀ j : Fin Y.length, X[e.symm j] = Y[j]) :
    FilMat.comp (FilMat.perm (k := k) e he) (FilMat.perm (k := k) e.symm hes) = FilMat.id k Y := by
  apply filMat_ext; intro i j
  change finSum k (fun r : Fin X.length =>
      k.mul (if i = e r then k.one else k.zero) (if r = e.symm j then k.one else k.zero)) =
    if i.val = j.val then k.one else k.zero
  rw [finSum_single k (e.symm j) _ (fun r hr => by simp [hr, cring_mul_zero])]
  rw [e.apply_symm_apply]
  simp only [ite_true, cring_mul_one]
  rcases Decidable.em (i = j) with hij | hij
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

-- FT4: Truncation triangle for any X : FilCpx k

lemma fil_trunc (k : CRing) (X : FilCpx k) :
    ∃ (X' X'' : FilCpx k)
      (i : FilHom X' X) (p : FilHom X X'') (d : FilHom X'' X'.shift),
      filGeZero k (X'.shiftFil (-1)) ∧ filLeZero k X'' ∧
      FilDistinguished k ⟨X', X, X'', i, p, d⟩ := by
  obtain ⟨e, he⟩ := splitPerm X.deg
  have hes : ∀ j : Fin (splitLe0 X.deg ++ splitGe1 X.deg).length,
      X.deg[e.symm j] = (splitLe0 X.deg ++ splitGe1 X.deg)[j] := fun j =>
    (he (e.symm j)).symm.trans
      (congrArg (fun idx : Fin (splitLe0 X.deg ++ splitGe1 X.deg).length =>
        (splitLe0 X.deg ++ splitGe1 X.deg)[idx]) (e.apply_symm_apply j))
  let L2 := splitLe0 X.deg
  let L1 := splitGe1 X.deg
  let P : FilMat k X.deg (L2 ++ L1) := FilMat.perm e he
  let Pinv : FilMat k (L2 ++ L1) X.deg := FilMat.perm e.symm hes
  have hPPinv : FilMat.comp P Pinv = FilMat.id k (L2 ++ L1) :=
    filMat_perm_comp_symm e he hes
  have hPinvP : FilMat.comp Pinv P = FilMat.id k X.deg := by
    have := filMat_perm_comp_symm (k := k) e.symm hes he
    exact this
  let d' : FilMat k (L2 ++ L1) (L2 ++ L1) := FilMat.comp P (FilMat.comp X.diff Pinv)
  have hd'_sq : FilMat.comp d' d' = FilMat.zero k (L2 ++ L1) (L2 ++ L1) := by
    dsimp only [d']
    calc FilMat.comp (FilMat.comp P (FilMat.comp X.diff Pinv)) (FilMat.comp P (FilMat.comp X.diff Pinv))
        = FilMat.comp P (FilMat.comp X.diff (FilMat.comp (FilMat.comp Pinv P) (FilMat.comp X.diff Pinv))) := by
            simp only [filMat_comp_assoc]
      _ = FilMat.comp P (FilMat.comp (FilMat.comp X.diff X.diff) Pinv) := by
            rw [hPinvP, filMat_id_comp]; simp only [filMat_comp_assoc]
      _ = FilMat.zero k (L2 ++ L1) (L2 ++ L1) := by
            rw [X.diff_sq, filMat_zero_comp, filMat_comp_zero]
  let d22 : FilMat k L2 L2 := FilMat.comp (FilMat.fst k L2 L1) (FilMat.comp d' (FilMat.inl k L2 L1))
  let d21 : FilMat k L1 L2 := FilMat.comp (FilMat.fst k L2 L1) (FilMat.comp d' (FilMat.inr k L2 L1))
  let d12 : FilMat k L2 L1 := FilMat.comp (FilMat.snd k L2 L1) (FilMat.comp d' (FilMat.inl k L2 L1))
  let d11 : FilMat k L1 L1 := FilMat.comp (FilMat.snd k L2 L1) (FilMat.comp d' (FilMat.inr k L2 L1))
  have hd21 : d21 = FilMat.zero k L1 L2 := by
    apply filMat_ext; intro a b
    have hlt : L2[a] < L1[b] :=
      Int.lt_of_le_of_lt (splitLe0_all X.deg a) (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) (splitGe1_all X.deg b))
    exact d21.filt a b hlt
  have hd'_eq : d' = blockMat d22 (FilMat.zero k L1 L2) d12 d11 := by
    apply filMat_biprod_ext_right
    · apply filMat_biprod_ext_left
      · rw [filMat_comp_assoc (FilMat.fst k L2 L1) d',
            filMat_comp_assoc (FilMat.fst k L2 L1) (blockMat _ _ _ _), blockMat_fst_inl]
      · rw [filMat_comp_assoc (FilMat.fst k L2 L1) d',
            filMat_comp_assoc (FilMat.fst k L2 L1) (blockMat _ _ _ _), blockMat_fst_inr, ← hd21]
    · apply filMat_biprod_ext_left
      · rw [filMat_comp_assoc (FilMat.snd k L2 L1) d',
            filMat_comp_assoc (FilMat.snd k L2 L1) (blockMat _ _ _ _), blockMat_snd_inl]
      · rw [filMat_comp_assoc (FilMat.snd k L2 L1) d',
            filMat_comp_assoc (FilMat.snd k L2 L1) (blockMat _ _ _ _), blockMat_snd_inr]
  have hd'_sq_blocks :
      blockMat (FilMat.comp d22 d22) (FilMat.zero k L1 L2)
               (FilMat.add (FilMat.comp d12 d22) (FilMat.comp d11 d12)) (FilMat.comp d11 d11) =
        blockMat (FilMat.zero k L2 L2) (FilMat.zero k L1 L2)
                 (FilMat.zero k L2 L1) (FilMat.zero k L1 L1) := by
    rw [blockMat_zero, ← hd'_sq, hd'_eq, blockMat_comp]
    simp only [filMat_comp_zero, filMat_zero_comp, filMat_add_zero, filMat_zero_add]
  have hd22_sq : FilMat.comp d22 d22 = FilMat.zero k L2 L2 := by
    have h := congrArg (fun m => FilMat.comp (FilMat.fst k L2 L1) (FilMat.comp m (FilMat.inl k L2 L1))) hd'_sq_blocks
    rw [blockMat_fst_inl, blockMat_fst_inl] at h; exact h
  have hd11_sq : FilMat.comp d11 d11 = FilMat.zero k L1 L1 := by
    have h := congrArg (fun m => FilMat.comp (FilMat.snd k L2 L1) (FilMat.comp m (FilMat.inr k L2 L1))) hd'_sq_blocks
    rw [blockMat_snd_inr, blockMat_snd_inr] at h; exact h
  have hd12_comm : FilMat.comp d11 d12 = FilMat.comp d12 (FilMat.neg d22) := by
    have h := congrArg (fun m => FilMat.comp (FilMat.snd k L2 L1) (FilMat.comp m (FilMat.inl k L2 L1))) hd'_sq_blocks
    rw [blockMat_snd_inl, blockMat_snd_inl] at h
    have h2 := congrArg (fun m => FilMat.add (FilMat.neg (FilMat.comp d12 d22)) m) h
    rw [← filMat_add_assoc, filMat_add_left_neg, filMat_zero_add, filMat_add_zero] at h2
    rw [filMat_comp_neg]
    exact h2
  let X1 : FilCpx k := ⟨L1, d11, hd11_sq⟩
  let X2 : FilCpx k := ⟨L2, d22, hd22_sq⟩
  let f12 : FilChainMap X2.shift X1 := ⟨d12, hd12_comm⟩
  have hConeDiff : (stdCone f12).diff = d' := by
    rw [hd'_eq]
    change blockMat (FilMat.neg (FilMat.neg d22)) (FilMat.zero k L1 L2) d12 d11 = _
    rw [filMat_neg_neg]
  have hConeIsoX : CatIso (filAddCat k) (stdCone f12) X :=
    { hom := FilHom.mk ⟨Pinv, by
        rw [hConeDiff]
        dsimp only [d']
        rw [← filMat_comp_assoc, hPinvP, filMat_id_comp]⟩
      inv := FilHom.mk ⟨P, by
        rw [hConeDiff]
        dsimp only [d']
        rw [filMat_comp_assoc, filMat_comp_assoc, hPinvP, filMat_comp_id]⟩
      hom_inv := congrArg FilHom.mk (filChainMap_ext hPinvP)
      inv_hom := congrArg FilHom.mk (filChainMap_ext hPPinv) }
  have hRot : FilDistinguished k (rotTriangle (stdTriangle f12)) := fil_rot_stdTriangle f12
  let isoX2 : CatIso (filAddCat k) X2.shift.shift X2 := catIso_symm (filShiftShiftIso k X2)
  let iMap : FilHom X1 X := (filAddCat k).comp hConeIsoX.hom (FilHom.mk (stdConeIn f12))
  let pMap : FilHom X X2 := (filAddCat k).comp isoX2.hom ((filAddCat k).comp (FilHom.mk (stdConeOut f12)) hConeIsoX.inv)
  let dMap : FilHom X2 X1.shift := (filAddCat k).comp ((filAddCat k).neg ((filShiftAuto k).F.map (FilHom.mk f12))) isoX2.inv
  have hDist : FilDistinguished k ⟨X1, X, X2, iMap, pMap, dMap⟩ := by
    obtain ⟨A, B, m, ⟨em⟩⟩ := hRot
    refine ⟨A, B, m, ⟨triangleIso_trans em {
      isoX := catIso_refl (filAddCat k) X1
      isoY := hConeIsoX
      isoZ := isoX2
      comm := ⟨by
          change (filAddCat k).comp hConeIsoX.hom (FilHom.mk (stdConeIn f12)) =
                 (filAddCat k).comp iMap ((filAddCat k).id X1)
          rw [(filAddCat k).comp_id],
        by
          change (filAddCat k).comp isoX2.hom (FilHom.mk (stdConeOut f12)) =
            (filAddCat k).comp ((filAddCat k).comp isoX2.hom
              ((filAddCat k).comp (FilHom.mk (stdConeOut f12)) hConeIsoX.inv)) hConeIsoX.hom
          rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, hConeIsoX.inv_hom, (filAddCat k).comp_id],
        by
          change (filAddCat k).comp ((filShiftAuto k).F.map ((filAddCat k).id X1))
                   ((filAddCat k).neg ((filShiftAuto k).F.map (FilHom.mk f12))) =
                 (filAddCat k).comp ((filAddCat k).comp ((filAddCat k).neg ((filShiftAuto k).F.map (FilHom.mk f12)))
                   isoX2.inv) isoX2.hom
          rw [(filShiftAuto k).F.map_id, (filAddCat k).id_comp,
              (filAddCat k).comp_assoc, isoX2.inv_hom, (filAddCat k).comp_id]⟩ }⟩⟩
  refine ⟨X1, X2, iMap, pMap, dMap, ?_, ?_, hDist⟩
  · refine ⟨X1.shiftFil (-1), fun idx => ?_, ⟨catIso_refl (filAddCat k) _⟩⟩
    have hget : (L1.map (· + (-1 : Int)))[idx] = L1[Fin.cast (List.length_map ..) idx] + (-1 : Int) :=
      List.getElem_map ..
    rw [hget]
    have h1 := splitGe1_all X.deg (Fin.cast (List.length_map ..) idx)
    have h2 : (1 : Int) + (-1 : Int) ≤ L1[Fin.cast (List.length_map ..) idx] + (-1 : Int) :=
      Int.add_le_add_right h1 (-1)
    exact h2
  · exact ⟨X2, fun idx => splitLe0_all X.deg idx, ⟨catIso_refl (filAddCat k) _⟩⟩

-- FT5: Bijectivity of pre/post-composition with alpha for X in F(>= 1), Y in F(<= 0)

lemma fil_alpha_iso_pre_concrete {k : CRing} (X Y : FilCpx k)
    (hX : ∀ i : Fin X.deg.length, (1 : Int) ≤ X.deg[i])
    (hY : ∀ j : Fin Y.deg.length, Y.deg[j] ≤ (0 : Int)) :
    Function.Bijective (fun f : FilHom (Y.shiftFil 1) X =>
      (filAddCat k).comp f ((filAlpha k).app Y)) := by
  let liftMat : FilMat k Y.deg X.deg → FilMat k (Y.deg.map (· + 1)) X.deg := fun m =>
    { entry := fun i j => m.entry i (Fin.cast (List.length_map ..) j)
      filt := fun i j hlt => by
        have hY1 : (Y.deg.map (· + 1))[j] = Y.deg[Fin.cast (List.length_map ..) j] + 1 :=
          List.getElem_map ..
        rw [hY1] at hlt
        have hle : Y.deg[Fin.cast (List.length_map ..) j] + 1 ≤ X.deg[i] :=
          Int.le_trans (Int.add_le_add_right (hY _) 1) (hX i)
        exact False.elim (Int.not_lt.mpr hle hlt) }
  let invMap : FilHom Y X → FilHom (Y.shiftFil 1) X :=
    Quot.lift (fun f : FilChainMap Y X =>
      FilHom.mk ⟨liftMat f.toMat, by
        apply filMat_ext; intro i j
        change finSum k (fun r : Fin X.deg.length =>
            k.mul (X.diff.entry i r) (f.toMat.entry r (Fin.cast (List.length_map ..) j))) =
          finSum k (fun r : Fin (Y.deg.map (· + 1)).length =>
            k.mul (f.toMat.entry i (Fin.cast (List.length_map ..) r))
                  (Y.diff.entry (Fin.cast (List.length_map ..) r) (Fin.cast (List.length_map ..) j)))
        rw [finSum_cast_eq (List.length_map ..) (fun r => k.mul (f.toMat.entry i r) (Y.diff.entry r _))]
        exact congrFun (congrFun (congrArg FilMat.entry f.comm) i) (Fin.cast (List.length_map ..) j)⟩)
      (fun f g h => by
        obtain ⟨s, hs⟩ := h
        apply filHom_sound
        refine ⟨liftMat s, ?_⟩
        apply filMat_ext; intro i j
        change k.add (f.toMat.entry i (Fin.cast (List.length_map ..) j))
                     (k.neg (g.toMat.entry i (Fin.cast (List.length_map ..) j))) =
          k.add (finSum k (fun r : Fin X.deg.length =>
                   k.mul (X.diff.entry i r) (s.entry r (Fin.cast (List.length_map ..) j))))
                (finSum k (fun r : Fin (Y.deg.map (· + 1)).length =>
                   k.mul (s.entry i (Fin.cast (List.length_map ..) r))
                         (Y.diff.entry (Fin.cast (List.length_map ..) r) (Fin.cast (List.length_map ..) j))))
        rw [finSum_cast_eq (List.length_map ..) (fun r => k.mul (s.entry i r) (Y.diff.entry r _))]
        exact congrFun (congrFun (congrArg FilMat.entry hs) i) (Fin.cast (List.length_map ..) j))
  have hLeft : Function.LeftInverse invMap (fun f => (filAddCat k).comp f ((filAlpha k).app Y)) := by
    intro f
    induction f using Quot.ind with
    | _ f =>
      apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
      change finSum k (fun r : Fin (Y.deg.map (· + 1)).length =>
          k.mul (f.toMat.entry i r) (if r.val = j.val then k.one else k.zero)) =
        f.toMat.entry i j
      rw [finSum_single k j _ (fun r hr => by
        have hne : r.val ≠ j.val := fun heq => hr (Fin.ext heq)
        simp [hne, cring_mul_zero])]
      simp [cring_mul_one]
  have hRight : Function.RightInverse invMap (fun f => (filAddCat k).comp f ((filAlpha k).app Y)) := by
    intro f
    induction f using Quot.ind with
    | _ f =>
      apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
      change finSum k (fun r : Fin (Y.deg.map (· + 1)).length =>
          k.mul (f.toMat.entry i (Fin.cast (List.length_map ..) r)) (if r.val = j.val then k.one else k.zero)) =
        f.toMat.entry i j
      rw [finSum_single k (Fin.cast (List.length_map ..).symm j) _ (fun r hr => by
        have hne : r.val ≠ j.val := fun heq => hr (Fin.ext heq)
        simp [hne, cring_mul_zero])]
      simp only [Fin.val_cast, ite_true, cring_mul_one]
      rfl
  exact ⟨hLeft.injective, hRight.surjective⟩

lemma fil_alpha_iso_post_concrete {k : CRing} (X Y : FilCpx k)
    (hX : ∀ i : Fin X.deg.length, (1 : Int) ≤ X.deg[i])
    (hY : ∀ j : Fin Y.deg.length, Y.deg[j] ≤ (0 : Int)) :
    Function.Bijective (fun f : FilHom Y X =>
      (filAddCat k).comp ((filAlpha k).app X) f) := by
  let unliftMat : FilMat k Y.deg (X.deg.map (· + 1)) → FilMat k Y.deg X.deg := fun m =>
    { entry := fun i j => m.entry (Fin.cast (List.length_map ..).symm i) j
      filt := fun i j hlt => by
        have hle : Y.deg[j] ≤ X.deg[i] :=
          Int.le_trans (hY j) (Int.le_trans (by decide : (0 : Int) ≤ 1) (hX i))
        exact False.elim (Int.not_lt.mpr hle hlt) }
  let invMap : FilHom Y (X.shiftFil 1) → FilHom Y X :=
    Quot.lift (fun f : FilChainMap Y (X.shiftFil 1) =>
      FilHom.mk ⟨unliftMat f.toMat, by
        apply filMat_ext; intro i j
        change finSum k (fun r : Fin X.deg.length =>
            k.mul (X.diff.entry i r) (f.toMat.entry (Fin.cast (List.length_map ..).symm r) j)) =
          finSum k (fun r : Fin Y.deg.length =>
            k.mul (f.toMat.entry (Fin.cast (List.length_map ..).symm i) r) (Y.diff.entry r j))
        have hL : finSum k (fun r : Fin X.deg.length =>
              k.mul (X.diff.entry i r) (f.toMat.entry (Fin.cast (List.length_map ..).symm r) j)) =
            finSum k (fun r : Fin (X.deg.map (· + 1)).length =>
              k.mul (X.diff.entry i (Fin.cast (List.length_map ..) r)) (f.toMat.entry r j)) := by
          rw [← finSum_cast_eq (List.length_map ..).symm]
          rfl
        rw [hL]
        exact congrFun (congrFun (congrArg FilMat.entry f.comm) (Fin.cast (List.length_map ..).symm i)) j⟩)
      (fun f g h => by
        obtain ⟨s, hs⟩ := h
        apply filHom_sound
        refine ⟨unliftMat s, ?_⟩
        apply filMat_ext; intro i j
        change k.add (f.toMat.entry (Fin.cast (List.length_map ..).symm i) j)
                     (k.neg (g.toMat.entry (Fin.cast (List.length_map ..).symm i) j)) =
          k.add (finSum k (fun r : Fin X.deg.length =>
                   k.mul (X.diff.entry i r) (s.entry (Fin.cast (List.length_map ..).symm r) j)))
                (finSum k (fun r : Fin Y.deg.length =>
                   k.mul (s.entry (Fin.cast (List.length_map ..).symm i) r) (Y.diff.entry r j)))
        have hL : finSum k (fun r : Fin X.deg.length =>
              k.mul (X.diff.entry i r) (s.entry (Fin.cast (List.length_map ..).symm r) j)) =
            finSum k (fun r : Fin (X.deg.map (· + 1)).length =>
              k.mul (X.diff.entry i (Fin.cast (List.length_map ..) r)) (s.entry r j)) := by
          rw [← finSum_cast_eq (List.length_map ..).symm]
          rfl
        rw [hL]
        exact congrFun (congrFun (congrArg FilMat.entry hs) (Fin.cast (List.length_map ..).symm i)) j)
  have hLeft : Function.LeftInverse invMap (fun f => (filAddCat k).comp ((filAlpha k).app X) f) := by
    intro f
    induction f using Quot.ind with
    | _ f =>
      apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
      change finSum k (fun r : Fin X.deg.length =>
          k.mul (if i.val = r.val then k.one else k.zero) (f.toMat.entry r j)) =
        f.toMat.entry i j
      rw [finSum_single k i _ (fun r hr => by
        have hne : i.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
        simp [hne, cring_zero_mul])]
      simp [k.one_mul]
  have hRight : Function.RightInverse invMap (fun f => (filAddCat k).comp ((filAlpha k).app X) f) := by
    intro f
    induction f using Quot.ind with
    | _ f =>
      apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
      change finSum k (fun r : Fin X.deg.length =>
          k.mul (if i.val = r.val then k.one else k.zero) (f.toMat.entry (Fin.cast (List.length_map ..).symm r) j)) =
        f.toMat.entry i j
      rw [finSum_single k (Fin.cast (List.length_map ..) i) _ (fun r hr => by
        have hne : i.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
        simp [hne, cring_zero_mul])]
      simp only [Fin.val_cast, ite_true, k.one_mul]
      rfl
  exact ⟨hLeft.injective, hRight.surjective⟩

-- Assemble FilteredTriangulatedCat for any CRing k

def filFTC (k : CRing) : FilteredTriangulatedCat where
  tri := filTriCat k
  s := filShiftFilAuto k
  s_comm_shift := filSCommShift k
  s_dist := fil_s_dist k
  alpha := filAlpha k
  alpha_comm_shift X := by
    apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
    change (FilMat.comp (FilMat.id k (X.deg.map (· + 1))) (FilMat.alphaMat k X.deg)).entry i j =
           (FilMat.alphaMat k X.deg).entry i j
    rw [filMat_id_comp]
  alpha_s X := by
    apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
    rfl
  geZero := filGeZero k
  leZero := filLeZero k
  geZero_iso e h := by
    obtain ⟨Z, hZ, ⟨eZ⟩⟩ := h
    exact ⟨Z, hZ, ⟨catIso_trans (catIso_symm e) eZ⟩⟩
  leZero_iso e h := by
    obtain ⟨Z, hZ, ⟨eZ⟩⟩ := h
    exact ⟨Z, hZ, ⟨catIso_trans (catIso_symm e) eZ⟩⟩
  geZero_shift X := by
    constructor
    · intro ⟨Y, hY, ⟨e⟩⟩
      exact ⟨Y.shift, hY, ⟨catIso_map (filShiftFunctor k) e⟩⟩
    · intro ⟨Y, hY, ⟨e⟩⟩
      exact ⟨Y.shift, hY, ⟨catIso_trans (filShiftShiftIso k X) (catIso_map (filShiftFunctor k) e)⟩⟩
  leZero_shift X := by
    constructor
    · intro ⟨Y, hY, ⟨e⟩⟩
      exact ⟨Y.shift, hY, ⟨catIso_map (filShiftFunctor k) e⟩⟩
    · intro ⟨Y, hY, ⟨e⟩⟩
      exact ⟨Y.shift, hY, ⟨catIso_trans (filShiftShiftIso k X) (catIso_map (filShiftFunctor k) e)⟩⟩
  geZero_cone {T} hD hX hY := by
    obtain ⟨X', hX', ⟨eX⟩⟩ := hX
    obtain ⟨Y', hY', ⟨eY⟩⟩ := hY
    obtain ⟨A, B, m, ⟨em⟩⟩ := hD
    have hDist' : FilDistinguished k
        ⟨X', Y', T.Z, (filAddCat k).comp eY.hom ((filAddCat k).comp T.f eX.inv),
         (filAddCat k).comp T.g eY.inv,
         (filAddCat k).comp ((filShiftAuto k).F.map eX.hom) T.h⟩ := by
      refine ⟨A, B, m, ⟨triangleIso_trans em {
        isoX := eX
        isoY := eY
        isoZ := catIso_refl (filAddCat k) T.Z
        comm := ⟨by rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, eX.inv_hom, (filAddCat k).comp_id],
                 by change (filAddCat k).comp ((filAddCat k).id T.Z) T.g =
                           (filAddCat k).comp ((filAddCat k).comp T.g eY.inv) eY.hom
                    rw [(filAddCat k).id_comp, (filAddCat k).comp_assoc, eY.inv_hom, (filAddCat k).comp_id],
                 by change (filAddCat k).comp ((filShiftAuto k).F.map eX.hom) T.h =
                           (filAddCat k).comp ((filAddCat k).comp ((filShiftAuto k).F.map eX.hom) T.h)
                             ((filAddCat k).id T.Z)
                    rw [(filAddCat k).comp_id]⟩ }⟩⟩
    revert hDist'
    generalize hg : (filAddCat k).comp eY.hom ((filAddCat k).comp T.f eX.inv) = g
    intro hDist'
    induction g using Quot.ind with
    | _ g =>
      obtain ⟨isoC, _⟩ := fil_dist_iso_std g _ _ hDist'
      refine ⟨stdCone g, fun i => ?_, ⟨catIso_symm isoC⟩⟩
      rcases Decidable.em (i.val < X'.deg.length) with hi | hi
      · change (0 : Int) ≤ (X'.deg ++ Y'.deg)[i.val]
        rw [List.getElem_append_left hi]
        exact hX' ⟨i.val, hi⟩
      · have hge : X'.deg.length ≤ i.val := Nat.not_lt.mp hi
        change (0 : Int) ≤ (X'.deg ++ Y'.deg)[i.val]
        rw [List.getElem_append_right hge]
        have hsub : i.val - X'.deg.length < Y'.deg.length :=
          Nat.sub_lt_left_of_lt_add hge (by rw [← List.length_append]; exact i.isLt)
        exact hY' ⟨i.val - X'.deg.length, hsub⟩
  leZero_cone {T} hD hX hY := by
    obtain ⟨X', hX', ⟨eX⟩⟩ := hX
    obtain ⟨Y', hY', ⟨eY⟩⟩ := hY
    obtain ⟨A, B, m, ⟨em⟩⟩ := hD
    have hDist' : FilDistinguished k
        ⟨X', Y', T.Z, (filAddCat k).comp eY.hom ((filAddCat k).comp T.f eX.inv),
         (filAddCat k).comp T.g eY.inv,
         (filAddCat k).comp ((filShiftAuto k).F.map eX.hom) T.h⟩ := by
      refine ⟨A, B, m, ⟨triangleIso_trans em {
        isoX := eX
        isoY := eY
        isoZ := catIso_refl (filAddCat k) T.Z
        comm := ⟨by rw [(filAddCat k).comp_assoc, (filAddCat k).comp_assoc, eX.inv_hom, (filAddCat k).comp_id],
                 by change (filAddCat k).comp ((filAddCat k).id T.Z) T.g =
                           (filAddCat k).comp ((filAddCat k).comp T.g eY.inv) eY.hom
                    rw [(filAddCat k).id_comp, (filAddCat k).comp_assoc, eY.inv_hom, (filAddCat k).comp_id],
                 by change (filAddCat k).comp ((filShiftAuto k).F.map eX.hom) T.h =
                           (filAddCat k).comp ((filAddCat k).comp ((filShiftAuto k).F.map eX.hom) T.h)
                             ((filAddCat k).id T.Z)
                    rw [(filAddCat k).comp_id]⟩ }⟩⟩
    revert hDist'
    generalize hg : (filAddCat k).comp eY.hom ((filAddCat k).comp T.f eX.inv) = g
    intro hDist'
    induction g using Quot.ind with
    | _ g =>
      obtain ⟨isoC, _⟩ := fil_dist_iso_std g _ _ hDist'
      refine ⟨stdCone g, fun i => ?_, ⟨catIso_symm isoC⟩⟩
      rcases Decidable.em (i.val < X'.deg.length) with hi | hi
      · change (X'.deg ++ Y'.deg)[i.val] ≤ (0 : Int)
        rw [List.getElem_append_left hi]
        exact hX' ⟨i.val, hi⟩
      · have hge : X'.deg.length ≤ i.val := Nat.not_lt.mp hi
        change (X'.deg ++ Y'.deg)[i.val] ≤ (0 : Int)
        rw [List.getElem_append_right hge]
        have hsub : i.val - X'.deg.length < Y'.deg.length :=
          Nat.sub_lt_left_of_lt_add hge (by rw [← List.length_append]; exact i.isLt)
        exact hY' ⟨i.val - X'.deg.length, hsub⟩
  ge_mono X h := by
    obtain ⟨Y, hY, ⟨e⟩⟩ := filGeZero_shiftFil_ge1 h
    exact ⟨Y, fun i => Int.le_trans (by decide : (0 : Int) ≤ 1) (hY i), ⟨e⟩⟩
  le_mono X h := by
    obtain ⟨Y, hY, ⟨e⟩⟩ := h
    refine ⟨Y.shiftFil (-1), fun i => ?_, ⟨catIso_map (filShiftFilFunctor k (-1)) e⟩⟩
    have hget : (Y.deg.map (· + (-1 : Int)))[i] = Y.deg[Fin.cast (List.length_map ..) i] + (-1 : Int) :=
      List.getElem_map ..
    rw [hget]
    exact Int.le_trans (Int.add_le_add_right (hY _) (-1)) (by decide : (0 : Int) + (-1 : Int) ≤ 0)
  exhaustive X := by
    let m := listMaxAbs X.deg
    refine ⟨-(m : Int), (m : Int), ?_, ?_⟩
    · have hneg : -(-(m : Int)) = Int.ofNat m := Int.neg_neg _
      rw [hneg]
      obtain ⟨e⟩ := filShiftFil_iterNat_iso k m X
      refine ⟨X.shiftFil (m : Int), fun i => ?_, ⟨e⟩⟩
      have hget : (X.deg.map (· + (m : Int)))[i] = X.deg[Fin.cast (List.length_map ..) i] + (m : Int) :=
        List.getElem_map ..
      rw [hget]
      have hb := (listMaxAbs_bound X.deg (Fin.cast (List.length_map ..) i)).1
      have h1 := Int.add_le_add_right hb (m : Int)
      rw [Int.add_left_neg] at h1
      exact h1
    · cases hm : m with
      | zero =>
        change filLeZero k (((filShiftFilAuto k).iterNat 0).obj X)
        refine ⟨X, fun i => ?_, ⟨catIso_refl (filAddCat k) X⟩⟩
        have hb := (listMaxAbs_bound X.deg i).2
        change X.deg[i] ≤ (m : Int) at hb
        rw [hm] at hb
        exact hb
      | succ m' =>
        change filLeZero k (((filShiftFilAuto k).iterInvNat (m' + 1)).obj X)
        obtain ⟨e⟩ := filShiftFil_iterInvNat_iso k (m' + 1) X
        refine ⟨X.shiftFil (-((m' + 1 : Nat) : Int)), fun i => ?_, ⟨e⟩⟩
        have hget : (X.deg.map (· + -((m' + 1 : Nat) : Int)))[i] =
            X.deg[Fin.cast (List.length_map ..) i] + -((m' + 1 : Nat) : Int) :=
          List.getElem_map ..
        rw [hget]
        have hb := (listMaxAbs_bound X.deg (Fin.cast (List.length_map ..) i)).2
        change X.deg[Fin.cast (List.length_map ..) i] ≤ (m : Int) at hb
        rw [hm] at hb
        have h1 := Int.add_le_add_right hb (-((m' + 1 : Nat) : Int))
        rw [Int.add_right_neg] at h1
        exact h1
  ortho X Y hX hY f := by
    obtain ⟨X', hX', ⟨eX⟩⟩ := filGeZero_shiftFil_ge1 hX
    obtain ⟨Y', hY', ⟨eY⟩⟩ := hY
    have hzero' : ∀ g : FilHom X' Y', g = (filAddCat k).zero := fun g => by
      induction g using Quot.ind with
      | _ g =>
        apply congrArg FilHom.mk; apply filChainMap_ext; apply filMat_ext; intro i j
        have hlt : Y'.deg[i] < X'.deg[j] :=
          Int.lt_of_le_of_lt (hY' i) (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) (hX' j))
        exact g.toMat.filt i j hlt
    calc f = (filAddCat k).comp ((filAddCat k).id Y) ((filAddCat k).comp f ((filAddCat k).id X)) := by
              rw [(filAddCat k).id_comp, (filAddCat k).comp_id]
      _ = (filAddCat k).comp eY.inv ((filAddCat k).comp ((filAddCat k).comp eY.hom ((filAddCat k).comp f eX.inv)) eX.hom) := by
              rw [← eY.inv_hom, ← eX.inv_hom]
              rw [(filAddCat k).comp_assoc eY.inv, (filAddCat k).comp_assoc eY.hom,
                  (filAddCat k).comp_assoc f]
      _ = (filAddCat k).zero := by
              rw [hzero' ((filAddCat k).comp eY.hom ((filAddCat k).comp f eX.inv)),
                  (filAddCat k).zero_comp, (filAddCat k).comp_zero]
  trunc := fil_trunc k
  alpha_iso_pre X Y hX hY := by
    obtain ⟨X', hX', ⟨eX⟩⟩ := filGeZero_shiftFil_ge1 hX
    obtain ⟨Y', hY', ⟨eY⟩⟩ := hY
    have hbij := fil_alpha_iso_pre_concrete X' Y' hX' hY'
    have hnat2 : (filAddCat k).comp ((filShiftFilFunctor k 1).map eY.inv) ((filAlpha k).app Y') =
                 (filAddCat k).comp ((filAlpha k).app Y) eY.inv :=
      (filAlpha k).naturality eY.inv
    let phi1 : FilHom (Y.shiftFil 1) X → FilHom (Y'.shiftFil 1) X' := fun f =>
      (filAddCat k).comp eX.hom ((filAddCat k).comp f ((filShiftFilFunctor k 1).map eY.inv))
    let phi1_inv : FilHom (Y'.shiftFil 1) X' → FilHom (Y.shiftFil 1) X := fun g =>
      (filAddCat k).comp eX.inv ((filAddCat k).comp g ((filShiftFilFunctor k 1).map eY.hom))
    let phi2 : FilHom Y X → FilHom Y' X' := fun f =>
      (filAddCat k).comp eX.hom ((filAddCat k).comp f eY.inv)
    let phi2_inv : FilHom Y' X' → FilHom Y X := fun g =>
      (filAddCat k).comp eX.inv ((filAddCat k).comp g eY.hom)
    let aY : (filAddCat k).Hom Y (Y.shiftFil 1) := (filAlpha k).app Y
    let aY' : (filAddCat k).Hom Y' (Y'.shiftFil 1) := (filAlpha k).app Y'
    have hnat2' : (filAddCat k).comp ((filShiftFilFunctor k 1).map eY.inv) aY' =
                  (filAddCat k).comp aY eY.inv := hnat2
    have hsq : ∀ f : FilHom (Y.shiftFil 1) X,
        phi2 ((filAddCat k).comp f aY) =
          (filAddCat k).comp (phi1 f) aY' := fun f => by
      change (filAddCat k).comp eX.hom ((filAddCat k).comp ((filAddCat k).comp f aY) eY.inv) =
             (filAddCat k).comp ((filAddCat k).comp eX.hom
               ((filAddCat k).comp f ((filShiftFilFunctor k 1).map eY.inv))) aY'
      rw [(filAddCat k).comp_assoc f aY eY.inv, ← hnat2',
          (filAddCat k).comp_assoc, (filAddCat k).comp_assoc]
    have h1_inv : ∀ f, phi1_inv (phi1 f) = f := fun f => by
      change (filAddCat k).comp eX.inv
               ((filAddCat k).comp ((filAddCat k).comp eX.hom ((filAddCat k).comp f ((filShiftFilFunctor k 1).map eY.inv)))
                 ((filShiftFilFunctor k 1).map eY.hom)) = f
      rw [← (filAddCat k).comp_assoc eX.inv, ← (filAddCat k).comp_assoc eX.inv eX.hom,
          eX.inv_hom, (filAddCat k).id_comp, (filAddCat k).comp_assoc,
          ← (filShiftFilFunctor k 1).map_comp, eY.inv_hom,
          (filShiftFilFunctor k 1).map_id, (filAddCat k).comp_id]
    have h1_inv' : ∀ g, phi1 (phi1_inv g) = g := fun g => by
      change (filAddCat k).comp eX.hom
               ((filAddCat k).comp ((filAddCat k).comp eX.inv ((filAddCat k).comp g ((filShiftFilFunctor k 1).map eY.hom)))
                 ((filShiftFilFunctor k 1).map eY.inv)) = g
      rw [← (filAddCat k).comp_assoc eX.hom, ← (filAddCat k).comp_assoc eX.hom eX.inv,
          eX.hom_inv, (filAddCat k).id_comp, (filAddCat k).comp_assoc,
          ← (filShiftFilFunctor k 1).map_comp, eY.hom_inv,
          (filShiftFilFunctor k 1).map_id, (filAddCat k).comp_id]
    have h2_inv : ∀ f, phi2_inv (phi2 f) = f := fun f => by
      change (filAddCat k).comp eX.inv
               ((filAddCat k).comp ((filAddCat k).comp eX.hom ((filAddCat k).comp f eY.inv)) eY.hom) = f
      rw [← (filAddCat k).comp_assoc eX.inv, ← (filAddCat k).comp_assoc eX.inv eX.hom,
          eX.inv_hom, (filAddCat k).id_comp, (filAddCat k).comp_assoc,
          eY.inv_hom, (filAddCat k).comp_id]
    constructor
    · intro f1 f2 heq
      have h : phi2 ((filAddCat k).comp f1 aY) = phi2 ((filAddCat k).comp f2 aY) := congrArg phi2 heq
      rw [hsq, hsq] at h
      have h' := hbij.1 h
      rw [← h1_inv f1, ← h1_inv f2, h']
    · intro g
      obtain ⟨f', hf'⟩ := hbij.2 (phi2 g)
      have hf'' : (filAddCat k).comp f' aY' = phi2 g := hf'
      refine ⟨phi1_inv f', ?_⟩
      change (filAddCat k).comp (phi1_inv f') aY = g
      rw [← h2_inv ((filAddCat k).comp (phi1_inv f') aY),
          hsq, h1_inv', hf'']
      exact h2_inv g
  alpha_iso_post X Y hX hY := by
    obtain ⟨X', hX', ⟨eX⟩⟩ := filGeZero_shiftFil_ge1 hX
    obtain ⟨Y', hY', ⟨eY⟩⟩ := hY
    have hbij := fil_alpha_iso_post_concrete X' Y' hX' hY'
    have hnat1 : (filAddCat k).comp ((filShiftFilFunctor k 1).map eX.hom) ((filAlpha k).app X) =
                 (filAddCat k).comp ((filAlpha k).app X') eX.hom :=
      (filAlpha k).naturality eX.hom
    let phi1 : FilHom Y X → FilHom Y' X' := fun f =>
      (filAddCat k).comp eX.hom ((filAddCat k).comp f eY.inv)
    let phi1_inv : FilHom Y' X' → FilHom Y X := fun g =>
      (filAddCat k).comp eX.inv ((filAddCat k).comp g eY.hom)
    let phi2 : FilHom Y (X.shiftFil 1) → FilHom Y' (X'.shiftFil 1) := fun f =>
      (filAddCat k).comp ((filShiftFilFunctor k 1).map eX.hom) ((filAddCat k).comp f eY.inv)
    let phi2_inv : FilHom Y' (X'.shiftFil 1) → FilHom Y (X.shiftFil 1) := fun g =>
      (filAddCat k).comp ((filShiftFilFunctor k 1).map eX.inv) ((filAddCat k).comp g eY.hom)
    let aX : (filAddCat k).Hom X (X.shiftFil 1) := (filAlpha k).app X
    let aX' : (filAddCat k).Hom X' (X'.shiftFil 1) := (filAlpha k).app X'
    have hnat1' : (filAddCat k).comp ((filShiftFilFunctor k 1).map eX.hom) aX =
                  (filAddCat k).comp aX' eX.hom := hnat1
    have hsq : ∀ f : FilHom Y X,
        phi2 ((filAddCat k).comp aX f) =
          (filAddCat k).comp aX' (phi1 f) := fun f => by
      change (filAddCat k).comp ((filShiftFilFunctor k 1).map eX.hom)
               ((filAddCat k).comp ((filAddCat k).comp aX f) eY.inv) =
             (filAddCat k).comp aX' ((filAddCat k).comp eX.hom ((filAddCat k).comp f eY.inv))
      rw [(filAddCat k).comp_assoc aX f eY.inv,
          ← (filAddCat k).comp_assoc ((filShiftFilFunctor k 1).map eX.hom) aX,
          hnat1', (filAddCat k).comp_assoc]
    have h1_inv : ∀ f, phi1_inv (phi1 f) = f := fun f => by
      change (filAddCat k).comp eX.inv
               ((filAddCat k).comp ((filAddCat k).comp eX.hom ((filAddCat k).comp f eY.inv)) eY.hom) = f
      rw [← (filAddCat k).comp_assoc eX.inv, ← (filAddCat k).comp_assoc eX.inv eX.hom,
          eX.inv_hom, (filAddCat k).id_comp, (filAddCat k).comp_assoc,
          eY.inv_hom, (filAddCat k).comp_id]
    have h1_inv' : ∀ g, phi1 (phi1_inv g) = g := fun g => by
      change (filAddCat k).comp eX.hom
               ((filAddCat k).comp ((filAddCat k).comp eX.inv ((filAddCat k).comp g eY.hom)) eY.inv) = g
      rw [← (filAddCat k).comp_assoc eX.hom, ← (filAddCat k).comp_assoc eX.hom eX.inv,
          eX.hom_inv, (filAddCat k).id_comp, (filAddCat k).comp_assoc,
          eY.hom_inv, (filAddCat k).comp_id]
    have h2_inv : ∀ f, phi2_inv (phi2 f) = f := fun f => by
      change (filAddCat k).comp ((filShiftFilFunctor k 1).map eX.inv)
               ((filAddCat k).comp ((filAddCat k).comp ((filShiftFilFunctor k 1).map eX.hom)
                 ((filAddCat k).comp f eY.inv)) eY.hom) = f
      rw [← (filAddCat k).comp_assoc ((filShiftFilFunctor k 1).map eX.inv),
          ← (filAddCat k).comp_assoc ((filShiftFilFunctor k 1).map eX.inv) ((filShiftFilFunctor k 1).map eX.hom),
          ← (filShiftFilFunctor k 1).map_comp, eX.inv_hom, (filShiftFilFunctor k 1).map_id,
          (filAddCat k).id_comp, (filAddCat k).comp_assoc, eY.inv_hom, (filAddCat k).comp_id]
    constructor
    · intro f1 f2 heq
      have h : phi2 ((filAddCat k).comp aX f1) = phi2 ((filAddCat k).comp aX f2) := congrArg phi2 heq
      rw [hsq, hsq] at h
      have h' := hbij.1 h
      rw [← h1_inv f1, ← h1_inv f2, h']
    · intro g
      obtain ⟨f', hf'⟩ := hbij.2 (phi2 g)
      have hf'' : (filAddCat k).comp aX' f' = phi2 g := hf'
      refine ⟨phi1_inv f', ?_⟩
      change (filAddCat k).comp aX (phi1_inv f') = g
      rw [← h2_inv ((filAddCat k).comp aX (phi1_inv f')),
          hsq, h1_inv', hf'', h2_inv]

-- ============================================================================
-- Section 5: Heart Witness, F_2 1-Periodic Example, and Main Solution
-- ============================================================================

def heartObj (k : CRing) : FilCpx k where
  deg := [0]
  diff := FilMat.zero k [0] [0]
  diff_sq := filMat_comp_zero _

lemma heartObj_inHeart (k : CRing) : (filFTC k).inHeart (heartObj k) := by
  refine ⟨⟨heartObj k, fun i => ?_, ⟨catIso_refl (filAddCat k) _⟩⟩,
          ⟨heartObj k, fun i => ?_, ⟨catIso_refl (filAddCat k) _⟩⟩⟩
  · cases i with | mk v hv => cases v with | zero => exact Int.le_refl 0 | succ v' => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv))
  · cases i with | mk v hv => cases v with | zero => exact Int.le_refl 0 | succ v' => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv))

lemma heartObj_id_ne_zero (k : CRing) (hk : k.one ≠ k.zero) :
    (filFTC k).tri.id (heartObj k) ≠ (filFTC k).tri.zero := by
  intro heq
  have hht := filHom_exact heq
  obtain ⟨s, hs⟩ := hht
  have h00 := congrFun (congrFun (congrArg FilMat.entry hs) ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
  change k.add k.one (k.neg k.zero) =
    k.add (finSum k (fun _ : Fin 1 => k.mul k.zero (s.entry ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩)))
          (finSum k (fun _ : Fin 1 => k.mul (s.entry ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) k.zero)) at h00
  dsimp only [finSum] at h00
  rw [cring_neg_zero, cring_add_zero, cring_zero_mul, cring_mul_zero,
      k.zero_add, k.zero_add] at h00
  exact hk h00

lemma filShift_iterNat_even (k : CRing) (X : FilCpx k) :
    ∀ m : Nat, (((filShiftAuto k).iterNat (2 * m)).obj X) = X
  | 0 => rfl
  | m + 1 => by
    have h2 : 2 * (m + 1) = (2 * m) + 1 + 1 := rfl
    rw [h2]
    change ((((filShiftAuto k).iterNat (2 * m)).obj X).shift).shift = X
    rw [filCpx_shift_shift, filShift_iterNat_even k X m]

lemma filShift_iterInvNat_even (k : CRing) (X : FilCpx k) :
    ∀ m : Nat, (((filShiftAuto k).iterInvNat (2 * m)).obj X) = X
  | 0 => rfl
  | m + 1 => by
    have h2 : 2 * (m + 1) = (2 * m) + 1 + 1 := rfl
    rw [h2]
    change ((((filShiftAuto k).iterInvNat (2 * m)).obj X).shift).shift = X
    rw [filCpx_shift_shift, filShift_iterInvNat_even k X m]

lemma filShift_iterInt_even (k : CRing) (X : FilCpx k) (n : Int) :
    (((filShiftAuto k).iterInt (2 * n)).obj X) = X := by
  cases n with
  | ofNat m =>
    exact filShift_iterNat_even k X m
  | negSucc m =>
    have h2 : (2 : Int) * Int.negSucc m = Int.negSucc (2 * m + 1) := by
      change (2 : Int) * (-(↑(m + 1) : Int)) = -(↑(2 * m + 1 + 1) : Int)
      rw [Int.mul_neg]
      exact congrArg Neg.neg (by
        change ((2 * (m + 1) : Nat) : Int) = ((2 * m + 1 + 1 : Nat) : Int)
        rfl)
    rw [h2]
    exact filShift_iterInvNat_even k X (m + 1)

lemma part2_infinite_family (k : CRing) (hk : k.one ≠ k.zero) :
    ∃ (F : FilteredTriangulatedCat) (E : F.tri.Obj),
      F.inHeart E ∧
      (∀ X : F.tri.Obj, F.tri.shift.F.obj (F.tri.shift.F.obj X) = X) ∧
      (∀ n : Int, ∃ f : F.tri.Hom E ((F.tri.shift.iterInt (2 * n)).obj E), f ≠ F.tri.zero) ∧
      (¬ Nonempty (BoundedTStructure F.tri)) ∧
      (¬ IsIso (F.alpha.app E)) := by
  let F := filFTC k
  let E := heartObj k
  have hHeart : F.inHeart E := heartObj_inHeart k
  have hIdNe : F.tri.id E ≠ F.tri.zero := heartObj_id_ne_zero k hk
  have hEven : ∀ n : Int, ∃ f : F.tri.Hom E ((F.tri.shift.iterInt (2 * n)).obj E), f ≠ F.tri.zero := by
    intro n
    have hEq : (F.tri.shift.iterInt (2 * n)).obj E = E := filShift_iterInt_even k E n
    rw [hEq]
    exact ⟨F.tri.id E, hIdNe⟩
  have hNoT : ¬ Nonempty (BoundedTStructure F.tri) := by
    intro ⟨bt⟩
    obtain ⟨N, hN⟩ := part1_bounded_t_obstruction F.tri bt E
    let m : Int := if N ≤ 0 then N - 1 else -1
    have h2m : 2 * m < N := by
      dsimp only [m]
      rcases Decidable.em (N ≤ 0) with hle | hle
      · simp only [hle, ↓reduceIte]
        have h1 : 2 * (N - 1) = (N + N) - 2 := by
          rw [Int.mul_sub, Int.two_mul, Int.mul_one]
        rw [h1]
        have h2 : N + N ≤ N := by
          have := Int.add_le_add_left hle N
          rw [Int.add_zero] at this
          exact this
        exact Int.lt_of_le_of_lt (Int.sub_le_sub_right h2 2) (by
          have : N - 2 < N := Int.sub_lt_self N (by decide : (0 : Int) < 2)
          exact this)
      · simp only [hle, ↓reduceIte]
        have hpos : (0 : Int) < N := Int.not_le.mp hle
        exact Int.lt_trans (by decide : (2 : Int) * (-1) < 0) hpos
    obtain ⟨f, hf⟩ := hEven m
    exact hf (hN (2 * m) h2m f)
  have hNotIso : ¬ IsIso (F.alpha.app E) :=
    (part5_negative_witness F E hHeart hIdNe).1
  exact ⟨F, E, hHeart, fun X => filCpx_shift_shift X, hEven, hNoT, hNotIso⟩

-- Strictly 1-periodic F_2 example (on Bool: neg = id)

def f2CRing : CRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

lemma f2_shift_eq_id (X : FilCpx f2CRing) : X.shift = X := by
  cases X with
  | mk deg diff hsq =>
    dsimp only [FilCpx.shift]
    congr 1

lemma f2_iterNat_eq (X : FilCpx f2CRing) :
    ∀ n : Nat, (((filShiftAuto f2CRing).iterNat n).obj X) = X
  | 0 => rfl
  | n + 1 => by
    change (((filShiftAuto f2CRing).iterNat n).obj X).shift = X
    rw [f2_shift_eq_id, f2_iterNat_eq X n]

lemma f2_iterInvNat_eq (X : FilCpx f2CRing) :
    ∀ n : Nat, (((filShiftAuto f2CRing).iterInvNat n).obj X) = X
  | 0 => rfl
  | n + 1 => by
    change (((filShiftAuto f2CRing).iterInvNat n).obj X).shift = X
    rw [f2_shift_eq_id, f2_iterInvNat_eq X n]

lemma f2_iterInt_eq (X : FilCpx f2CRing) (n : Int) :
    (((filShiftAuto f2CRing).iterInt n).obj X) = X := by
  cases n with
  | ofNat m => exact f2_iterNat_eq X m
  | negSucc m => exact f2_iterInvNat_eq X (m + 1)

lemma part3_f2_one_periodic :
    ∃ (F : FilteredTriangulatedCat) (E : F.tri.Obj),
      F.inHeart E ∧
      (∀ X : F.tri.Obj, F.tri.shift.F.obj X = X) ∧
      (∀ n : Int, ∃ f : F.tri.Hom E ((F.tri.shift.iterInt n).obj E), f ≠ F.tri.zero) ∧
      (¬ Nonempty (BoundedTStructure F.tri)) ∧
      (¬ IsIso (F.alpha.app E)) := by
  let F := filFTC f2CRing
  let E := heartObj f2CRing
  have hne : f2CRing.one ≠ f2CRing.zero := fun h => Bool.noConfusion h
  have hHeart : F.inHeart E := heartObj_inHeart f2CRing
  have hIdNe : F.tri.id E ≠ F.tri.zero := heartObj_id_ne_zero f2CRing hne
  have hAll : ∀ n : Int, ∃ f : F.tri.Hom E ((F.tri.shift.iterInt n).obj E), f ≠ F.tri.zero := by
    intro n
    have hEq : (F.tri.shift.iterInt n).obj E = E := f2_iterInt_eq E n
    rw [hEq]
    exact ⟨F.tri.id E, hIdNe⟩
  have hNoT : ¬ Nonempty (BoundedTStructure F.tri) := by
    intro ⟨bt⟩
    obtain ⟨N, hN⟩ := part1_bounded_t_obstruction F.tri bt E
    obtain ⟨f, hf⟩ := hAll (N - 1)
    exact hf (hN (N - 1) (Int.sub_lt_self N (by decide : (0 : Int) < 1)) f)
  have hNotIso : ¬ IsIso (F.alpha.app E) :=
    (part5_negative_witness F E hHeart hIdNe).1
  exact ⟨F, E, hHeart, f2_shift_eq_id, hAll, hNoT, hNotIso⟩

end OMA.S_mo_321154.Proof

theorem OMA.solution : type_of% @OMA.S_mo_321154.main :=
  ⟨OMA.S_mo_321154.Proof.part1_bounded_t_obstruction,
   OMA.S_mo_321154.Proof.part2_infinite_family,
   OMA.S_mo_321154.Proof.part3_f2_one_periodic,
   OMA.S_mo_321154.Proof.part4_truncation_functoriality,
   OMA.S_mo_321154.Proof.part5_negative_witness⟩
