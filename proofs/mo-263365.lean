import OMAStatements.S_mo_263365
import Mathlib.Logic.Equiv.Defs

namespace OMA.P_mo_263365

open OMA.S_mo_263365

/-! ### Section 1: Commutative Ring and Koszul Sign Lemmas -/

section RingAndSign

theorem r_add_right_neg (R : CommRingData) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

theorem r_neg_zero (R : CommRingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [R.add_zero] at h
  exact h

theorem r_neg_eq_of_add_eq_zero (R : CommRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : a = R.neg b := by
  calc
    a = R.add a R.zero := (R.add_zero a).symm
    _ = R.add a (R.add b (R.neg b)) := by rw [r_add_right_neg]
    _ = R.add (R.add a b) (R.neg b) := (R.add_assoc a b (R.neg b)).symm
    _ = R.add R.zero (R.neg b) := by rw [h]
    _ = R.neg b := R.zero_add (R.neg b)

theorem r_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_eq_of_add_eq_zero R (r_add_right_neg R a)).symm

theorem r_neg_add (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply r_neg_eq_of_add_eq_zero R
  calc
    R.add (R.add (R.neg a) (R.neg b)) (R.add a b)
      = R.add (R.neg a) (R.add (R.neg b) (R.add a b)) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add (R.add (R.neg b) a) b) := by rw [← R.add_assoc (R.neg b)]
    _ = R.add (R.neg a) (R.add (R.add a (R.neg b)) b) := by rw [R.add_comm (R.neg b) a]
    _ = R.add (R.neg a) (R.add a (R.add (R.neg b) b)) := by rw [R.add_assoc a]
    _ = R.add (R.neg a) (R.add a R.zero) := by rw [R.add_left_neg]
    _ = R.add (R.neg a) a := by rw [R.add_zero]
    _ = R.zero := R.add_left_neg a

theorem r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.add_zero]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

theorem r_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

theorem r_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply r_neg_eq_of_add_eq_zero R
  rw [← R.right_distrib, R.add_left_neg, r_zero_mul]

theorem r_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_neg_mul, R.mul_comm]

theorem signPow_zero (R : CommRingData) : signPow R 0 = R.one := by
  simp [signPow]

theorem signPow_neg_one (R : CommRingData) : signPow R (-1) = R.neg R.one := by
  simp [signPow]

theorem signPow_add (R : CommRingData) (m n : Int) :
    signPow R (m + n) = R.mul (signPow R m) (signPow R n) := by
  unfold signPow
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn, R.one_mul]
  · have hmn : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, hmn, R.one_mul]
  · have hmn : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, hmn, R.mul_one]
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn, r_neg_mul, r_mul_neg, R.one_mul, r_neg_neg]

theorem signPow_add_one (R : CommRingData) (n : Int) :
    signPow R (n + 1) = R.neg (signPow R n) := by
  rw [signPow_add]
  have h1 : signPow R 1 = R.neg R.one := by simp [signPow]
  rw [h1, r_mul_neg, R.mul_one]

theorem signPow_sq (R : CommRingData) (n : Int) :
    R.mul (signPow R n) (signPow R n) = R.one := by
  unfold signPow
  by_cases h : n % 2 = 0
  · simp [h, R.one_mul]
  · simp [h, r_neg_mul, r_mul_neg, R.one_mul, r_neg_neg]

end RingAndSign

/-! ### Section 2: General DG-Category and DG-Functor Lemmas -/

section DgCatGeneral

theorem dg_add_right_neg {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} (f : C.Hom x y) : C.add f (C.neg f) = C.zero x y := by
  rw [hC.add_comm, hC.add_left_neg]

theorem dg_eq_zero_of_add_self {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} {f : C.Hom x y} (h : C.add f f = f) : f = C.zero x y := by
  have h2 := congrArg (C.add (C.neg f)) h
  rw [← hC.add_assoc, hC.add_left_neg, hC.zero_add] at h2
  exact h2

theorem dg_zero_smul {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} (f : C.Hom x y) : C.smul R.zero f = C.zero x y := by
  apply dg_eq_zero_of_add_self hC
  rw [← hC.add_smul, R.add_zero]

theorem dg_smul_zero {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} (r : R.Carrier) : C.smul r (C.zero x y) = C.zero x y := by
  apply dg_eq_zero_of_add_self hC
  rw [← hC.smul_add, hC.add_zero]

theorem dg_neg_smul {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} (r : R.Carrier) (f : C.Hom x y) :
    C.smul (R.neg r) f = C.neg (C.smul r f) := by
  have h1 : C.add (C.smul (R.neg r) f) (C.smul r f) = C.zero x y := by
    rw [← hC.add_smul, R.add_left_neg, dg_zero_smul hC]
  calc
    C.smul (R.neg r) f
      = C.add (C.smul (R.neg r) f) (C.zero x y) := (hC.add_zero _).symm
    _ = C.add (C.smul (R.neg r) f) (C.add (C.smul r f) (C.neg (C.smul r f))) := by
        rw [dg_add_right_neg hC]
    _ = C.add (C.add (C.smul (R.neg r) f) (C.smul r f)) (C.neg (C.smul r f)) :=
        (hC.add_assoc _ _ _).symm
    _ = C.add (C.zero x y) (C.neg (C.smul r f)) := by rw [h1]
    _ = C.neg (C.smul r f) := hC.zero_add _

theorem dg_comp_zero_left {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y z : C.Obj} (g : C.Hom x y) : C.comp (C.zero y z) g = C.zero x z := by
  apply dg_eq_zero_of_add_self hC
  rw [← hC.comp_add_left, hC.add_zero]

theorem dg_comp_zero_right {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y z : C.Obj} (f : C.Hom y z) : C.comp f (C.zero x y) = C.zero x z := by
  apply dg_eq_zero_of_add_self hC
  rw [← hC.comp_add_right, hC.add_zero]

theorem dg_proj_zero {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} (n : Int) : C.proj n (C.zero x y) = C.zero x y := by
  apply dg_eq_zero_of_add_self hC
  rw [← hC.proj_add, hC.add_zero]

theorem dg_d_zero {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} : C.d (C.zero x y) = C.zero x y := by
  apply dg_eq_zero_of_add_self hC
  rw [← hC.d_add, hC.add_zero]

theorem dg_d_id {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C) (x : C.Obj) :
    C.d (C.id x) = C.zero x x := by
  apply dg_eq_zero_of_add_self hC
  have h := hC.d_comp 0 (C.id x) (C.id x) (hC.id_homog x)
  rw [hC.id_comp, hC.comp_id, hC.id_comp, signPow_zero, hC.one_smul] at h
  exact h.symm

theorem dg_homog_smul {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} {n : Int} (r : R.Carrier) {f : C.Hom x y} (hf : C.IsHomog n f) :
    C.IsHomog n (C.smul r f) := by
  dsimp [RawDgCat.IsHomog] at hf ⊢
  rw [hC.proj_smul, hf]

theorem dg_homog_add {R : CommRingData} {C : RawDgCat R} (hC : IsDgCat C)
    {x y : C.Obj} {n : Int} {f g : C.Hom x y} (hf : C.IsHomog n f) (hg : C.IsHomog n g) :
    C.IsHomog n (C.add f g) := by
  dsimp [RawDgCat.IsHomog] at hf hg ⊢
  rw [hC.proj_add, hf, hg]

theorem dg_functor_map_zero {R : CommRingData} {C D : RawDgCat R}
    (hC : IsDgCat C) (hD : IsDgCat D) (F : DgFunctor C D) (x y : C.Obj) :
    F.val.map (C.zero x y) = D.zero (F.val.obj x) (F.val.obj y) := by
  apply dg_eq_zero_of_add_self hD
  rw [← F.property.map_add, hC.add_zero]

def idRawDgFunctor {R : CommRingData} (C : RawDgCat R) : RawDgFunctor C C where
  obj := fun x => x
  map := fun f => f

def idDgFunctor {R : CommRingData} (C : RawDgCat R) : DgFunctor C C :=
  ⟨idRawDgFunctor C, {
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_proj := fun _ _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map_d := fun _ => rfl
  }⟩

theorem compDgFunctor_id_left {R : CommRingData} {C D : RawDgCat R} (F : DgFunctor C D) :
    compDgFunctor (idDgFunctor D) F = F := by
  apply Subtype.ext
  rfl

theorem compDgFunctor_id_right {R : CommRingData} {C D : RawDgCat R} (F : DgFunctor C D) :
    compDgFunctor F (idDgFunctor C) = F := by
  apply Subtype.ext
  rfl

theorem compDgFunctor_assoc {R : CommRingData} {A B C D : RawDgCat R}
    (H : DgFunctor C D) (G : DgFunctor B C) (F : DgFunctor A B) :
    compDgFunctor (compDgFunctor H G) F = compDgFunctor H (compDgFunctor G F) := by
  apply Subtype.ext
  rfl

theorem dgFunctor_ext {R : CommRingData} {C D : RawDgCat R} {F G : DgFunctor C D}
    (hobj : F.val.obj = G.val.obj)
    (hmap : ∀ (x y : C.Obj) (f : C.Hom x y), HEq (F.val.map f) (G.val.map f)) :
    F = G := by
  apply Subtype.ext
  cases F with
  | mk Fv Fp =>
    cases G with
    | mk Gv Gp =>
      cases Fv with
      | mk Fo Fm =>
        cases Gv with
        | mk Go Gm =>
          dsimp at hobj hmap
          subst hobj
          have hmeq : @Fm = @Gm := by
            funext x y f
            exact eq_of_heq (hmap x y f)
          subst hmeq
          rfl

/-- Isomorphism of small dg-categories. -/
structure DgIso {R : CommRingData} (C D : RawDgCat R) where
  toFun : DgFunctor C D
  invFun : DgFunctor D C
  left_inv : compDgFunctor invFun toFun = idDgFunctor C
  right_inv : compDgFunctor toFun invFun = idDgFunctor D

def DgIso.refl {R : CommRingData} (C : RawDgCat R) : DgIso C C where
  toFun := idDgFunctor C
  invFun := idDgFunctor C
  left_inv := compDgFunctor_id_left _
  right_inv := compDgFunctor_id_left _

def DgIso.symm {R : CommRingData} {C D : RawDgCat R} (e : DgIso C D) : DgIso D C where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def DgIso.trans {R : CommRingData} {A B C : RawDgCat R}
    (e₁ : DgIso A B) (e₂ : DgIso B C) : DgIso A C where
  toFun := compDgFunctor e₂.toFun e₁.toFun
  invFun := compDgFunctor e₁.invFun e₂.invFun
  left_inv := by
    rw [compDgFunctor_assoc, ← compDgFunctor_assoc e₂.invFun e₂.toFun e₁.toFun,
        e₂.left_inv, compDgFunctor_id_left, e₁.left_inv]
  right_inv := by
    rw [compDgFunctor_assoc, ← compDgFunctor_assoc e₁.toFun e₁.invFun e₂.invFun,
        e₁.right_inv, compDgFunctor_id_left, e₂.right_inv]

theorem DgIso.left_inv_obj {R : CommRingData} {C D : RawDgCat R} (e : DgIso C D) (x : C.Obj) :
    e.invFun.val.obj (e.toFun.val.obj x) = x := by
  have h := congrArg (fun F => F.val.obj x) e.left_inv
  exact h

theorem DgIso.right_inv_obj {R : CommRingData} {C D : RawDgCat R} (e : DgIso C D) (y : D.Obj) :
    e.toFun.val.obj (e.invFun.val.obj y) = y := by
  have h := congrArg (fun F => F.val.obj y) e.right_inv
  exact h

end DgCatGeneral

/-! ### Section 3: Constructive Free R-Modules -/

section FreeModule

def evalList (R : CommRingData) {α : Type} [DecidableEq α] :
    List (R.Carrier × α) → α → R.Carrier
  | [], _ => R.zero
  | p :: t, a => if p.2 = a then R.add p.1 (evalList R t a) else evalList R t a

def FreeModRel (R : CommRingData) {α : Type} [DecidableEq α]
    (l₁ l₂ : List (R.Carrier × α)) : Prop :=
  ∀ a, evalList R l₁ a = evalList R l₂ a

abbrev FreeMod (R : CommRingData) (α : Type) [DecidableEq α] : Type :=
  Quot (FreeModRel R (α := α))

theorem evalList_append (R : CommRingData) {α : Type} [DecidableEq α]
    (l₁ l₂ : List (R.Carrier × α)) (a : α) :
    evalList R (l₁ ++ l₂) a = R.add (evalList R l₁ a) (evalList R l₂ a) := by
  induction l₁ with
  | nil =>
      simp only [List.nil_append, evalList]
      exact (R.zero_add _).symm
  | cons p t ih =>
      simp only [List.cons_append, evalList]
      split
      · rw [ih, R.add_assoc]
      · exact ih

theorem evalList_neg (R : CommRingData) {α : Type} [DecidableEq α]
    (l : List (R.Carrier × α)) (a : α) :
    evalList R (l.map fun p => (R.neg p.1, p.2)) a = R.neg (evalList R l a) := by
  induction l with
  | nil =>
      simp only [List.map_nil, evalList]
      exact (r_neg_zero R).symm
  | cons p t ih =>
      simp only [List.map_cons, evalList]
      split
      · rw [ih, r_neg_add]
      · exact ih

theorem evalList_smul (R : CommRingData) {α : Type} [DecidableEq α]
    (r : R.Carrier) (l : List (R.Carrier × α)) (a : α) :
    evalList R (l.map fun p => (R.mul r p.1, p.2)) a = R.mul r (evalList R l a) := by
  induction l with
  | nil =>
      simp only [List.map_nil, evalList]
      exact (r_mul_zero R r).symm
  | cons p t ih =>
      simp only [List.map_cons, evalList]
      split
      · rw [ih, R.left_distrib]
      · exact ih

theorem evalList_filter (R : CommRingData) {α : Type} [DecidableEq α]
    (pred : α → Bool) (l : List (R.Carrier × α)) (a : α) :
    evalList R (l.filter fun p => pred p.2) a =
      if pred a = true then evalList R l a else R.zero := by
  induction l with
  | nil =>
      simp only [List.filter_nil, evalList, ite_self]
  | cons p t ih =>
      simp only [List.filter_cons]
      cases hpred : pred p.2 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalList]
          rw [ih]
          by_cases heq : p.2 = a
          · subst heq; simp [hpred]
          · simp [heq]
      | true =>
          simp only [↓reduceIte, evalList]
          rw [ih]
          by_cases heq : p.2 = a
          · subst heq; simp [hpred]
          · simp [heq]

theorem evalList_filter_ne (R : CommRingData) {α : Type} [DecidableEq α]
    (a₀ : α) (l : List (R.Carrier × α)) (a : α) :
    evalList R (l.filter fun p => decide (p.2 ≠ a₀)) a =
      if a = a₀ then R.zero else evalList R l a := by
  rw [evalList_filter R (fun x => decide (x ≠ a₀)) l a]
  by_cases h : a = a₀ <;> simp [h]

namespace FreeMod

def eval {R : CommRingData} {α : Type} [DecidableEq α]
    (u : FreeMod R α) (a : α) : R.Carrier :=
  Quot.lift (fun l => evalList R l a) (fun _ _ h => h a) u

theorem ext {R : CommRingData} {α : Type} [DecidableEq α]
    {u v : FreeMod R α} (h : ∀ a, eval u a = eval v a) : u = v := by
  induction u using Quot.ind with
  | _ lu =>
    induction v using Quot.ind with
    | _ lv => exact Quot.sound h

def zero {R : CommRingData} {α : Type} [DecidableEq α] : FreeMod R α :=
  Quot.mk _ []

def single {R : CommRingData} {α : Type} [DecidableEq α]
    (a : α) (r : R.Carrier) : FreeMod R α :=
  Quot.mk _ [(r, a)]

def add {R : CommRingData} {α : Type} [DecidableEq α]
    (u v : FreeMod R α) : FreeMod R α :=
  Quot.lift₂ (fun l₁ l₂ => Quot.mk _ (l₁ ++ l₂))
    (fun l₁ l₂ l₂' h => Quot.sound fun a => by rw [evalList_append, evalList_append, h a])
    (fun l₁ l₁' l₂ h => Quot.sound fun a => by rw [evalList_append, evalList_append, h a])
    u v

def neg {R : CommRingData} {α : Type} [DecidableEq α]
    (u : FreeMod R α) : FreeMod R α :=
  Quot.lift (fun l => Quot.mk _ (l.map fun p => (R.neg p.1, p.2)))
    (fun l₁ l₂ h => Quot.sound fun a => by rw [evalList_neg, evalList_neg, h a])
    u

def smul {R : CommRingData} {α : Type} [DecidableEq α]
    (r : R.Carrier) (u : FreeMod R α) : FreeMod R α :=
  Quot.lift (fun l => Quot.mk _ (l.map fun p => (R.mul r p.1, p.2)))
    (fun l₁ l₂ h => Quot.sound fun a => by rw [evalList_smul, evalList_smul, h a])
    u

def filterBasis {R : CommRingData} {α : Type} [DecidableEq α]
    (pred : α → Bool) (u : FreeMod R α) : FreeMod R α :=
  Quot.lift (fun l => Quot.mk _ (l.filter fun p => pred p.2))
    (fun l₁ l₂ h => Quot.sound fun a => by rw [evalList_filter, evalList_filter, h a])
    u

theorem eval_zero {R : CommRingData} {α : Type} [DecidableEq α] (a : α) :
    eval (zero : FreeMod R α) a = R.zero := rfl

theorem eval_single {R : CommRingData} {α : Type} [DecidableEq α]
    (a b : α) (r : R.Carrier) :
    eval (single a r : FreeMod R α) b = if a = b then r else R.zero := by
  show evalList R [(r, a)] b = _
  simp only [evalList]
  split
  · exact R.add_zero r
  · rfl

theorem eval_add {R : CommRingData} {α : Type} [DecidableEq α]
    (u v : FreeMod R α) (a : α) :
    eval (add u v) a = R.add (eval u a) (eval v a) := by
  induction u using Quot.ind with
  | _ lu =>
    induction v using Quot.ind with
    | _ lv => exact evalList_append R lu lv a

theorem eval_neg {R : CommRingData} {α : Type} [DecidableEq α]
    (u : FreeMod R α) (a : α) :
    eval (neg u) a = R.neg (eval u a) := by
  induction u using Quot.ind with
  | _ lu => exact evalList_neg R lu a

theorem eval_smul {R : CommRingData} {α : Type} [DecidableEq α]
    (r : R.Carrier) (u : FreeMod R α) (a : α) :
    eval (smul r u) a = R.mul r (eval u a) := by
  induction u using Quot.ind with
  | _ lu => exact evalList_smul R r lu a

theorem eval_filterBasis {R : CommRingData} {α : Type} [DecidableEq α]
    (pred : α → Bool) (u : FreeMod R α) (a : α) :
    eval (filterBasis pred u) a = if pred a = true then eval u a else R.zero := by
  induction u using Quot.ind with
  | _ lu => exact evalList_filter R pred lu a

theorem add_assoc {R : CommRingData} {α : Type} [DecidableEq α]
    (u v w : FreeMod R α) : add (add u v) w = add u (add v w) := by
  apply ext; intro a; simp only [eval_add]; exact R.add_assoc _ _ _

theorem zero_add {R : CommRingData} {α : Type} [DecidableEq α]
    (u : FreeMod R α) : add zero u = u := by
  apply ext; intro a; simp only [eval_add, eval_zero]; exact R.zero_add _

theorem add_zero {R : CommRingData} {α : Type} [DecidableEq α]
    (u : FreeMod R α) : add u zero = u := by
  apply ext; intro a; simp only [eval_add, eval_zero]; exact R.add_zero _

theorem add_comm {R : CommRingData} {α : Type} [DecidableEq α]
    (u v : FreeMod R α) : add u v = add v u := by
  apply ext; intro a; simp only [eval_add]; exact R.add_comm _ _

theorem add_left_neg {R : CommRingData} {α : Type} [DecidableEq α]
    (u : FreeMod R α) : add (neg u) u = zero := by
  apply ext; intro a; simp only [eval_add, eval_neg, eval_zero]; exact R.add_left_neg _

theorem smul_add {R : CommRingData} {α : Type} [DecidableEq α]
    (r : R.Carrier) (u v : FreeMod R α) : smul r (add u v) = add (smul r u) (smul r v) := by
  apply ext; intro a; simp only [eval_smul, eval_add]; exact R.left_distrib _ _ _

theorem add_smul {R : CommRingData} {α : Type} [DecidableEq α]
    (r s : R.Carrier) (u : FreeMod R α) : smul (R.add r s) u = add (smul r u) (smul s u) := by
  apply ext; intro a; simp only [eval_smul, eval_add]; exact R.right_distrib _ _ _

theorem mul_smul {R : CommRingData} {α : Type} [DecidableEq α]
    (r s : R.Carrier) (u : FreeMod R α) : smul (R.mul r s) u = smul r (smul s u) := by
  apply ext; intro a; simp only [eval_smul]; exact R.mul_assoc _ _ _

theorem one_smul {R : CommRingData} {α : Type} [DecidableEq α]
    (u : FreeMod R α) : smul R.one u = u := by
  apply ext; intro a; simp only [eval_smul]; exact R.one_mul _

theorem smul_zero {R : CommRingData} {α : Type} [DecidableEq α]
    (r : R.Carrier) : smul r (zero : FreeMod R α) = zero := by
  apply ext; intro a; simp only [eval_smul, eval_zero]; exact r_mul_zero R r

theorem smul_single {R : CommRingData} {α : Type} [DecidableEq α]
    (r s : R.Carrier) (a : α) : smul r (single a s) = single a (R.mul r s) := by
  apply ext; intro b; simp only [eval_smul, eval_single]
  split
  · rfl
  · exact r_mul_zero R r

/-- General R-module structure for universal linear lifting out of `FreeMod R α`. -/
structure RMod (R : CommRingData) where
  M : Type
  zero : M
  add : M → M → M
  neg : M → M
  smul : R.Carrier → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

theorem RMod.zero_smul {R : CommRingData} (N : RMod R) (x : N.M) :
    N.smul R.zero x = N.zero := by
  have h1 : N.add (N.smul R.zero x) (N.smul R.zero x) = N.smul R.zero x := by
    rw [← N.add_smul, R.add_zero]
  have h2 := congrArg (N.add (N.neg (N.smul R.zero x))) h1
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2

def sumMod {R : CommRingData} {α : Type} (N : RMod R)
    (g : α → N.M) : List (R.Carrier × α) → N.M
  | [] => N.zero
  | p :: t => N.add (N.smul p.1 (g p.2)) (sumMod N g t)

theorem sumMod_split {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) (a₀ : α) (l : List (R.Carrier × α)) :
    sumMod N g l =
      N.add (N.smul (evalList R l a₀) (g a₀))
        (sumMod N g (l.filter fun p => decide (p.2 ≠ a₀))) := by
  induction l with
  | nil =>
      simp only [sumMod, evalList, List.filter_nil]
      rw [N.zero_smul, N.zero_add]
  | cons p t ih =>
      simp only [sumMod, evalList, List.filter_cons]
      by_cases heq : p.2 = a₀
      · subst heq
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih, N.add_smul, N.add_assoc]
      · simp only [heq, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, sumMod]
        rw [ih, ← N.add_assoc, N.add_comm (N.smul p.1 (g p.2)), N.add_assoc]

theorem sumMod_eq_of_rel_aux {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) :
    ∀ (n : Nat) (l₁ l₂ : List (R.Carrier × α)),
      l₁.length + l₂.length ≤ n → FreeModRel R l₁ l₂ →
      sumMod N g l₁ = sumMod N g l₂
  | 0, l₁, l₂, hlen, _ => by
      cases l₁ with
      | nil =>
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hlen
      | cons _ _ => simp at hlen
  | n + 1, l₁, l₂, hlen, hrel => by
      cases l₁ with
      | nil =>
          cases l₂ with
          | nil => rfl
          | cons p t =>
              have hlen_lt : (List.filter (fun q => decide (q.2 ≠ p.2)) t).length ≤ t.length :=
                List.length_filter_le _ _
              have hfilt : List.filter (fun q => decide (q.2 ≠ p.2)) (p :: t) =
                  List.filter (fun q => decide (q.2 ≠ p.2)) t := by simp
              have hrel' : FreeModRel R [] (List.filter (fun q => decide (q.2 ≠ p.2)) t) := by
                intro a
                rw [← hfilt, evalList_filter_ne]
                have ha := hrel a
                simp only [evalList] at ha ⊢
                split
                · rfl
                · exact ha
              rw [sumMod_split N g p.2 (p :: t)]
              have hz : evalList R (p :: t) p.2 = R.zero := (hrel p.2).symm
              rw [hz, N.zero_smul, N.zero_add, hfilt]
              exact sumMod_eq_of_rel_aux N g n []
                (List.filter (fun q => decide (q.2 ≠ p.2)) t)
                (by simp only [List.length_nil, List.length_cons, Nat.zero_add] at hlen ⊢; omega)
                hrel'
      | cons p t =>
          have hfilt1 : List.filter (fun q => decide (q.2 ≠ p.2)) (p :: t) =
              List.filter (fun q => decide (q.2 ≠ p.2)) t := by simp
          have hlen1 : (List.filter (fun q => decide (q.2 ≠ p.2)) t).length ≤ t.length :=
            List.length_filter_le _ _
          have hlen2 : (List.filter (fun q => decide (q.2 ≠ p.2)) l₂).length ≤ l₂.length :=
            List.length_filter_le _ _
          have hrel' : FreeModRel R
              (List.filter (fun q => decide (q.2 ≠ p.2)) t)
              (List.filter (fun q => decide (q.2 ≠ p.2)) l₂) := by
            intro a
            rw [← hfilt1, evalList_filter_ne, evalList_filter_ne, hrel a]
          rw [sumMod_split N g p.2 (p :: t), sumMod_split N g p.2 l₂, hfilt1, hrel p.2]
          rw [sumMod_eq_of_rel_aux N g n
            (List.filter (fun q => decide (q.2 ≠ p.2)) t)
            (List.filter (fun q => decide (q.2 ≠ p.2)) l₂)
            (by simp only [List.length_cons] at hlen; omega) hrel']

/-- Universal linear lift `FreeMod R α -> N.M` into any `R`-module `N`. -/
def liftMod {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) (u : FreeMod R α) : N.M :=
  Quot.lift (sumMod N g)
    (fun l₁ l₂ hrel => sumMod_eq_of_rel_aux N g (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) hrel)
    u

theorem sumMod_append {R : CommRingData} {α : Type} (N : RMod R)
    (g : α → N.M) (l₁ l₂ : List (R.Carrier × α)) :
    sumMod N g (l₁ ++ l₂) = N.add (sumMod N g l₁) (sumMod N g l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, sumMod]; exact (N.zero_add _).symm
  | cons p t ih => simp only [List.cons_append, sumMod]; rw [ih, N.add_assoc]

theorem sumMod_smul {R : CommRingData} {α : Type} (N : RMod R)
    (g : α → N.M) (r : R.Carrier) (l : List (R.Carrier × α)) :
    sumMod N g (l.map fun p => (R.mul r p.1, p.2)) = N.smul r (sumMod N g l) := by
  have hzero : N.smul r N.zero = N.zero := by
    have h1 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
      rw [← N.smul_add, N.add_zero]
    have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
    rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2
  induction l with
  | nil => simp only [List.map_nil, sumMod]; exact hzero.symm
  | cons p t ih =>
      simp only [List.map_cons, sumMod]
      rw [ih, N.smul_add, N.mul_smul]

theorem liftMod_zero {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) : liftMod N g zero = N.zero := rfl

theorem liftMod_single {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) (a : α) (r : R.Carrier) :
    liftMod N g (single a r) = N.smul r (g a) := by
  show N.add (N.smul r (g a)) N.zero = N.smul r (g a)
  exact N.add_zero _

theorem liftMod_single_one {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) (a : α) :
    liftMod N g (single a R.one) = g a := by
  rw [liftMod_single, N.one_smul]

theorem liftMod_add {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) (u v : FreeMod R α) :
    liftMod N g (add u v) = N.add (liftMod N g u) (liftMod N g v) := by
  induction u using Quot.ind with
  | _ lu =>
    induction v using Quot.ind with
    | _ lv => exact sumMod_append N g lu lv

theorem liftMod_smul {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (g : α → N.M) (r : R.Carrier) (u : FreeMod R α) :
    liftMod N g (smul r u) = N.smul r (liftMod N g u) := by
  induction u using Quot.ind with
  | _ lu => exact sumMod_smul N g r lu

theorem liftMod_unique {R : CommRingData} {α : Type} [DecidableEq α] (N : RMod R)
    (f₁ f₂ : FreeMod R α → N.M)
    (hadd₁ : ∀ u v, f₁ (add u v) = N.add (f₁ u) (f₁ v))
    (hsmul₁ : ∀ r u, f₁ (smul r u) = N.smul r (f₁ u))
    (hadd₂ : ∀ u v, f₂ (add u v) = N.add (f₂ u) (f₂ v))
    (hsmul₂ : ∀ r u, f₂ (smul r u) = N.smul r (f₂ u))
    (hbasis : ∀ a, f₁ (single a R.one) = f₂ (single a R.one)) :
    ∀ u, f₁ u = f₂ u := by
  have hz₁ : f₁ zero = N.zero := by
    have h1 : N.add (f₁ zero) (f₁ zero) = f₁ zero := by rw [← hadd₁, add_zero]
    have h2 := congrArg (N.add (N.neg (f₁ zero))) h1
    rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2
  have hz₂ : f₂ zero = N.zero := by
    have h1 : N.add (f₂ zero) (f₂ zero) = f₂ zero := by rw [← hadd₂, add_zero]
    have h2 := congrArg (N.add (N.neg (f₂ zero))) h1
    rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2
  intro u
  induction u using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact hz₁.trans hz₂.symm
    | cons p t ih =>
        have hcons : Quot.mk (FreeModRel R (α := α)) (p :: t) =
            add (smul p.1 (single p.2 R.one)) (Quot.mk _ t) := by
          apply ext; intro a
          rw [eval_add, eval_smul, eval_single]
          show evalList R (p :: t) a = _
          simp only [evalList]
          split
          · rw [R.mul_one]; rfl
          · rw [r_mul_zero, R.zero_add]; rfl
        rw [hcons, hadd₁, hadd₂, hsmul₁, hsmul₂, hbasis p.2, ih]

abbrev freeRMod (R : CommRingData) (α : Type) [DecidableEq α] : RMod R where
  M := FreeMod R α
  zero := zero
  add := add
  neg := neg
  smul := smul
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_left_neg := add_left_neg
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul

abbrev dgHomRMod {R : CommRingData} {D : RawDgCat R} (hD : IsDgCat D) (x y : D.Obj) : RMod R where
  M := D.Hom x y
  zero := D.zero x y
  add := D.add
  neg := D.neg
  smul := D.smul
  add_assoc := hD.add_assoc
  zero_add := hD.zero_add
  add_zero := hD.add_zero
  add_comm := hD.add_comm
  add_left_neg := hD.add_left_neg
  smul_add := hD.smul_add
  add_smul := hD.add_smul
  mul_smul := hD.mul_smul
  one_smul := hD.one_smul

def liftLinear {R : CommRingData} {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → FreeMod R β) (u : FreeMod R α) : FreeMod R β :=
  liftMod (freeRMod R β) g u

end FreeMod

end FreeModule


/-! ### Section 4: Free DG-Quivers, DG-Category Structure, and Universal Functor Extension -/

section FreeDgQuivers

structure GenSpec (n : Nat) where
  src : Fin n
  tgt : Fin n
  deg : Int
deriving DecidableEq

structure GrQuiver where
  numObj : Nat
  numGen : Nat
  gen : Fin numGen → GenSpec numObj

def isValidPath (Q : GrQuiver) (x : Fin Q.numObj) :
    Fin Q.numObj → List (Fin Q.numGen) → Bool
  | y, [] => decide (x = y)
  | z, i :: rest =>
      decide ((Q.gen i).tgt = z) && isValidPath Q x (Q.gen i).src rest

abbrev Path (Q : GrQuiver) (x y : Fin Q.numObj) : Type :=
  { l : List (Fin Q.numGen) // isValidPath Q x y l = true }

def Path.nil (Q : GrQuiver) (x : Fin Q.numObj) : Path Q x x :=
  ⟨[], by simp [isValidPath]⟩

def Path.single (Q : GrQuiver) (i : Fin Q.numGen) :
    Path Q (Q.gen i).src (Q.gen i).tgt :=
  ⟨[i], by simp [isValidPath]⟩

theorem isValidPath_append (Q : GrQuiver) {x y z : Fin Q.numObj}
    (l₁ l₂ : List (Fin Q.numGen))
    (h₁ : isValidPath Q y z l₁ = true) (h₂ : isValidPath Q x y l₂ = true) :
    isValidPath Q x z (l₁ ++ l₂) = true := by
  induction l₁ generalizing z with
  | nil =>
      simp only [isValidPath, decide_eq_true_eq] at h₁
      subst h₁
      exact h₂
  | cons i rest ih =>
      simp only [List.cons_append, isValidPath, Bool.and_eq_true, decide_eq_true_eq] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

def Path.append {Q : GrQuiver} {x y z : Fin Q.numObj}
    (p : Path Q y z) (q : Path Q x y) : Path Q x z :=
  ⟨p.val ++ q.val, isValidPath_append Q p.val q.val p.property q.property⟩

theorem Path.append_assoc {Q : GrQuiver} {w x y z : Fin Q.numObj}
    (p : Path Q y z) (q : Path Q x y) (r : Path Q w x) :
    (p.append q).append r = p.append (q.append r) := by
  apply Subtype.ext
  exact List.append_assoc p.val q.val r.val

theorem Path.nil_append {Q : GrQuiver} {x y : Fin Q.numObj} (p : Path Q x y) :
    (Path.nil Q y).append p = p := by
  apply Subtype.ext
  exact List.nil_append p.val

theorem Path.append_nil {Q : GrQuiver} {x y : Fin Q.numObj} (p : Path Q x y) :
    p.append (Path.nil Q x) = p := by
  apply Subtype.ext
  exact List.append_nil p.val

def listDeg (Q : GrQuiver) : List (Fin Q.numGen) → Int
  | [] => 0
  | i :: rest => (Q.gen i).deg + listDeg Q rest

def Path.deg {Q : GrQuiver} {x y : Fin Q.numObj} (p : Path Q x y) : Int :=
  listDeg Q p.val

theorem listDeg_append (Q : GrQuiver) (l₁ l₂ : List (Fin Q.numGen)) :
    listDeg Q (l₁ ++ l₂) = listDeg Q l₁ + listDeg Q l₂ := by
  induction l₁ with
  | nil => simp [listDeg]
  | cons i rest ih => simp [listDeg, ih, Int.add_assoc]

theorem Path.deg_single (Q : GrQuiver) (i : Fin Q.numGen) :
    (Path.single Q i).deg = (Q.gen i).deg := by
  simp [Path.deg, Path.single, listDeg]

theorem Path.deg_append {Q : GrQuiver} {x y z : Fin Q.numObj}
    (p : Path Q y z) (q : Path Q x y) :
    (p.append q).deg = p.deg + q.deg :=
  listDeg_append Q p.val q.val

def pathComp {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) : FreeMod R (Path Q x z) :=
  FreeMod.liftLinear (fun p => FreeMod.liftLinear (fun q => FreeMod.single (p.append q) R.one) v) u

theorem pathComp_single {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (p : Path Q y z) (q : Path Q x y) :
    pathComp (FreeMod.single p R.one : FreeMod R (Path Q y z))
             (FreeMod.single q R.one) =
      FreeMod.single (p.append q) R.one := by
  dsimp [pathComp, FreeMod.liftLinear]
  rw [FreeMod.liftMod_single_one, FreeMod.liftMod_single_one]

theorem pathComp_add_left {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (u₁ u₂ : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) :
    pathComp (FreeMod.add u₁ u₂) v = FreeMod.add (pathComp u₁ v) (pathComp u₂ v) :=
  FreeMod.liftMod_add _ _ u₁ u₂

theorem pathComp_smul_left {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (r : R.Carrier) (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) :
    pathComp (FreeMod.smul r u) v = FreeMod.smul r (pathComp u v) :=
  FreeMod.liftMod_smul _ _ r u

theorem pathComp_zero_left {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (v : FreeMod R (Path Q x y)) :
    pathComp (FreeMod.zero : FreeMod R (Path Q y z)) v = FreeMod.zero := rfl

theorem pathComp_add_right {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (u : FreeMod R (Path Q y z)) (v₁ v₂ : FreeMod R (Path Q x y)) :
    pathComp u (FreeMod.add v₁ v₂) = FreeMod.add (pathComp u v₁) (pathComp u v₂) := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q x z))
    (fun u => pathComp u (FreeMod.add v₁ v₂))
    (fun u => FreeMod.add (pathComp u v₁) (pathComp u v₂))
  · intro a b; exact pathComp_add_left a b _
  · intro r a; exact pathComp_smul_left r a _
  · intro a b
    rw [pathComp_add_left, pathComp_add_left,
        FreeMod.add_assoc, ← FreeMod.add_assoc (pathComp b v₁),
        FreeMod.add_comm (pathComp b v₁), FreeMod.add_assoc, ← FreeMod.add_assoc]
  · intro r a
    dsimp [FreeMod.freeRMod]
    rw [pathComp_smul_left, pathComp_smul_left, FreeMod.smul_add]
  · intro p
    dsimp [pathComp, FreeMod.liftLinear]
    rw [FreeMod.liftMod_single_one, FreeMod.liftMod_single_one, FreeMod.liftMod_single_one]
    exact FreeMod.liftMod_add _ _ v₁ v₂

theorem pathComp_smul_right {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (r : R.Carrier) (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) :
    pathComp u (FreeMod.smul r v) = FreeMod.smul r (pathComp u v) := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q x z))
    (fun u => pathComp u (FreeMod.smul r v))
    (fun u => FreeMod.smul r (pathComp u v))
  · intro a b; exact pathComp_add_left a b _
  · intro s a; exact pathComp_smul_left s a _
  · intro a b; rw [pathComp_add_left, FreeMod.smul_add]
  · intro s a; rw [pathComp_smul_left, ← FreeMod.mul_smul, R.mul_comm, FreeMod.mul_smul]
  · intro p
    dsimp [pathComp, FreeMod.liftLinear]
    rw [FreeMod.liftMod_single_one, FreeMod.liftMod_single_one]
    exact FreeMod.liftMod_smul _ _ r v

theorem pathComp_zero_right {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (u : FreeMod R (Path Q y z)) :
    pathComp u (FreeMod.zero : FreeMod R (Path Q x y)) = FreeMod.zero := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q x z))
    (fun u => pathComp u FreeMod.zero) (fun _ => FreeMod.zero)
  · intro a b; exact pathComp_add_left a b _
  · intro r a; exact pathComp_smul_left r a _
  · intro _ _; exact (FreeMod.add_zero _).symm
  · intro r _; exact (FreeMod.smul_zero r).symm
  · intro p; dsimp [pathComp, FreeMod.liftLinear]; rw [FreeMod.liftMod_single_one]; rfl

theorem pathComp_assoc {R : CommRingData} {Q : GrQuiver} {w x y z : Fin Q.numObj}
    (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) (t : FreeMod R (Path Q w x)) :
    pathComp (pathComp u v) t = pathComp u (pathComp v t) := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q w z))
    (fun u => pathComp (pathComp u v) t) (fun u => pathComp u (pathComp v t))
  · intro a b; rw [pathComp_add_left, pathComp_add_left]
  · intro r a; rw [pathComp_smul_left, pathComp_smul_left]
  · intro a b; rw [pathComp_add_left]
  · intro r a; rw [pathComp_smul_left]
  · intro p
    apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q w z))
      (fun v => pathComp (pathComp (FreeMod.single p R.one) v) t)
      (fun v => pathComp (FreeMod.single p R.one) (pathComp v t))
    · intro a b; rw [pathComp_add_right, pathComp_add_left]
    · intro r a; rw [pathComp_smul_right, pathComp_smul_left]
    · intro a b; rw [pathComp_add_left, pathComp_add_right]
    · intro r a; rw [pathComp_smul_left, pathComp_smul_right]
    · intro q
      apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q w z))
        (fun t => pathComp (pathComp (FreeMod.single p R.one) (FreeMod.single q R.one)) t)
        (fun t => pathComp (FreeMod.single p R.one) (pathComp (FreeMod.single q R.one) t))
      · intro a b; rw [pathComp_add_right]
      · intro r a; rw [pathComp_smul_right]
      · intro a b; rw [pathComp_add_right, pathComp_add_right]
      · intro r a; rw [pathComp_smul_right, pathComp_smul_right]
      · intro s
        rw [pathComp_single, pathComp_single, pathComp_single, pathComp_single, Path.append_assoc]

theorem pathComp_id_left {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (u : FreeMod R (Path Q x y)) :
    pathComp (FreeMod.single (Path.nil Q y) R.one) u = u := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q x y))
    (fun u => pathComp (FreeMod.single (Path.nil Q y) R.one) u) (fun u => u)
  · intro a b; exact pathComp_add_right _ a b
  · intro r a; exact pathComp_smul_right r _ a
  · intro _ _; rfl
  · intro _ _; rfl
  · intro p; rw [pathComp_single, Path.nil_append]

theorem pathComp_id_right {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (u : FreeMod R (Path Q x y)) :
    pathComp u (FreeMod.single (Path.nil Q x) R.one) = u := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q x y))
    (fun u => pathComp u (FreeMod.single (Path.nil Q x) R.one)) (fun u => u)
  · intro a b; exact pathComp_add_left a b _
  · intro r a; exact pathComp_smul_left r a _
  · intro _ _; rfl
  · intro _ _; rfl
  · intro p; rw [pathComp_single, Path.append_nil]

def projMod {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (n : Int) (u : FreeMod R (Path Q x y)) : FreeMod R (Path Q x y) :=
  FreeMod.filterBasis (fun p => decide (p.deg = n)) u

theorem projMod_add {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (n : Int) (u v : FreeMod R (Path Q x y)) :
    projMod n (FreeMod.add u v) = FreeMod.add (projMod n u) (projMod n v) := by
  apply FreeMod.ext; intro p
  simp only [projMod, FreeMod.eval_filterBasis, FreeMod.eval_add]
  split
  · rfl
  · exact (R.add_zero R.zero).symm

theorem projMod_smul {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (n : Int) (r : R.Carrier) (u : FreeMod R (Path Q x y)) :
    projMod n (FreeMod.smul r u) = FreeMod.smul r (projMod n u) := by
  apply FreeMod.ext; intro p
  simp only [projMod, FreeMod.eval_filterBasis, FreeMod.eval_smul]
  split
  · rfl
  · exact (r_mul_zero R r).symm

theorem projMod_single {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (n : Int) (p : Path Q x y) (r : R.Carrier) :
    projMod n (FreeMod.single p r) = if p.deg = n then FreeMod.single p r else FreeMod.zero := by
  apply FreeMod.ext; intro q
  simp only [projMod, FreeMod.eval_filterBasis, FreeMod.eval_single, decide_eq_true_eq]
  by_cases hdeg : p.deg = n
  · simp only [hdeg, ↓reduceIte, FreeMod.eval_single]
    by_cases hpq : p = q
    · subst hpq; simp [hdeg]
    · simp [hpq]
  · simp only [hdeg, ↓reduceIte, FreeMod.eval_zero]
    by_cases hpq : p = q
    · subst hpq; simp [hdeg]
    · simp [hpq]

theorem projMod_single_self {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (p : Path Q x y) (r : R.Carrier) :
    projMod p.deg (FreeMod.single p r) = FreeMod.single p r := by
  rw [projMod_single]; simp

theorem projMod_zero {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj} (n : Int) :
    projMod n (FreeMod.zero : FreeMod R (Path Q x y)) = FreeMod.zero := by
  apply FreeMod.ext; intro p
  simp only [projMod, FreeMod.eval_filterBasis, FreeMod.eval_zero, ite_self]

theorem projMod_comp_single {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (m n : Int) (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y))
    (hu : projMod m u = u) (hv : projMod n v = v) :
    projMod (m + n) (pathComp u v) = pathComp u v := by
  rw [← hu, ← hv]
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q x z))
    (fun u => projMod (m + n) (pathComp (projMod m u) (projMod n v)))
    (fun u => pathComp (projMod m u) (projMod n v))
  · intro a b; rw [projMod_add, pathComp_add_left, projMod_add]
  · intro r a; rw [projMod_smul, pathComp_smul_left, projMod_smul]
  · intro a b; rw [projMod_add, pathComp_add_left]
  · intro r a; rw [projMod_smul, pathComp_smul_left]
  · intro p
    rw [projMod_single]
    by_cases hp : p.deg = m
    · simp only [hp, ↓reduceIte]
      apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path Q x z))
        (fun v => projMod (m + n) (pathComp (FreeMod.single p R.one) (projMod n v)))
        (fun v => pathComp (FreeMod.single p R.one) (projMod n v))
      · intro a b; rw [projMod_add, pathComp_add_right, projMod_add]
      · intro r a; rw [projMod_smul, pathComp_smul_right, projMod_smul]
      · intro a b; rw [projMod_add, pathComp_add_right]
      · intro r a; rw [projMod_smul, pathComp_smul_right]
      · intro q
        rw [projMod_single]
        by_cases hq : q.deg = n
        · simp only [hq, ↓reduceIte, pathComp_single, projMod_single, Path.deg_append, hp]
        · simp only [hq, ↓reduceIte, pathComp_zero_right, projMod_zero]
    · simp only [hp, ↓reduceIte, pathComp_zero_left, projMod_zero]

/-- A finite graded quiver with a boundary morphism for each generator. -/
structure FreeDgQuiver (R : CommRingData) where
  Q : GrQuiver
  bdry : ∀ i : Fin Q.numGen, FreeMod R (Path Q (Q.gen i).src (Q.gen i).tgt)

def dPathList {R : CommRingData} (H : FreeDgQuiver R) (x : Fin H.Q.numObj) :
    ∀ (y : Fin H.Q.numObj) (l : List (Fin H.Q.numGen)),
      isValidPath H.Q x y l = true → FreeMod R (Path H.Q x y)
  | _, [], _ => FreeMod.zero
  | z, i :: rest, hvalid => by
      have htgt : (H.Q.gen i).tgt = z := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        exact hvalid.1
      have hrest : isValidPath H.Q x (H.Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid
        exact hvalid.2
      subst htgt
      exact FreeMod.add
        (pathComp (H.bdry i) (FreeMod.single ⟨rest, hrest⟩ R.one))
        (FreeMod.smul (signPow R (H.Q.gen i).deg)
          (pathComp (FreeMod.single (Path.single H.Q i) R.one)
            (dPathList H x (H.Q.gen i).src rest hrest)))

def dFree {R : CommRingData} (H : FreeDgQuiver R) {x y : Fin H.Q.numObj}
    (u : FreeMod R (Path H.Q x y)) : FreeMod R (Path H.Q x y) :=
  FreeMod.liftLinear (fun p => dPathList H x y p.val p.property) u

abbrev FreeDgQuiver.toRawDgCat {R : CommRingData} (H : FreeDgQuiver R) : RawDgCat R where
  Obj := Fin H.Q.numObj
  Hom := fun x y => FreeMod R (Path H.Q x y)
  zero := fun _ _ => FreeMod.zero
  add := FreeMod.add
  neg := FreeMod.neg
  smul := FreeMod.smul
  proj := projMod
  id := fun x => FreeMod.single (Path.nil H.Q x) R.one
  comp := pathComp
  d := dFree H

structure IsCellQuiver {R : CommRingData} (H : FreeDgQuiver R) : Prop where
  bdry_homog : ∀ i : Fin H.Q.numGen,
    projMod ((H.Q.gen i).deg + 1) (H.bdry i) = H.bdry i
  bdry_closed : ∀ i : Fin H.Q.numGen, dFree H (H.bdry i) = FreeMod.zero

theorem dFree_add {R : CommRingData} (H : FreeDgQuiver R) {x y : Fin H.Q.numObj}
    (u v : FreeMod R (Path H.Q x y)) :
    dFree H (FreeMod.add u v) = FreeMod.add (dFree H u) (dFree H v) :=
  FreeMod.liftMod_add _ _ u v

theorem dFree_smul {R : CommRingData} (H : FreeDgQuiver R) {x y : Fin H.Q.numObj}
    (r : R.Carrier) (u : FreeMod R (Path H.Q x y)) :
    dFree H (FreeMod.smul r u) = FreeMod.smul r (dFree H u) :=
  FreeMod.liftMod_smul _ _ r u

theorem dFree_zero {R : CommRingData} (H : FreeDgQuiver R) {x y : Fin H.Q.numObj} :
    dFree H (FreeMod.zero : FreeMod R (Path H.Q x y)) = FreeMod.zero := rfl

theorem dFree_single {R : CommRingData} (H : FreeDgQuiver R) {x y : Fin H.Q.numObj}
    (p : Path H.Q x y) :
    dFree H (FreeMod.single p R.one) = dPathList H x y p.val p.property := by
  dsimp [dFree, FreeMod.liftLinear]
  exact FreeMod.liftMod_single_one _ _ p

theorem dFree_gen {R : CommRingData} (H : FreeDgQuiver R) (i : Fin H.Q.numGen) :
    dFree H (FreeMod.single (Path.single H.Q i) R.one) = H.bdry i := by
  rw [dFree_single]
  dsimp [Path.single, dPathList]
  change FreeMod.add (pathComp (H.bdry i) (FreeMod.single (Path.nil H.Q (H.Q.gen i).src) R.one)) _ = _
  rw [pathComp_id_right, pathComp_zero_right, FreeMod.smul_zero, FreeMod.add_zero]

theorem dPathList_homog {R : CommRingData} (H : FreeDgQuiver R) (hH : IsCellQuiver H)
    (x y : Fin H.Q.numObj) (l : List (Fin H.Q.numGen)) (hvalid : isValidPath H.Q x y l = true) :
    projMod (listDeg H.Q l + 1) (dPathList H x y l hvalid) = dPathList H x y l hvalid := by
  induction l generalizing y with
  | nil => dsimp [dPathList]; exact projMod_zero _
  | cons i rest ih =>
      have htgt : (H.Q.gen i).tgt = y := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
      have hrest : isValidPath H.Q x (H.Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid; exact hvalid.2
      subst htgt
      dsimp [dPathList, listDeg]
      rw [projMod_add, projMod_smul]
      have hdeg1 : (H.Q.gen i).deg + listDeg H.Q rest + 1 =
          ((H.Q.gen i).deg + 1) + listDeg H.Q rest := by omega
      have hdeg2 : (H.Q.gen i).deg + listDeg H.Q rest + 1 =
          (H.Q.gen i).deg + (listDeg H.Q rest + 1) := by omega
      have h1 : projMod ((H.Q.gen i).deg + listDeg H.Q rest + 1)
          (pathComp (H.bdry i) (FreeMod.single ⟨rest, hrest⟩ R.one)) =
          pathComp (H.bdry i) (FreeMod.single ⟨rest, hrest⟩ R.one) := by
        rw [hdeg1]
        exact projMod_comp_single _ _ _ _ (hH.bdry_homog i) (projMod_single_self ⟨rest, hrest⟩ R.one)
      have h2 : projMod ((H.Q.gen i).deg + listDeg H.Q rest + 1)
          (pathComp (FreeMod.single (Path.single H.Q i) R.one)
            (dPathList H x (H.Q.gen i).src rest hrest)) =
          pathComp (FreeMod.single (Path.single H.Q i) R.one)
            (dPathList H x (H.Q.gen i).src rest hrest) := by
        rw [hdeg2]
        exact projMod_comp_single _ _ _ _
          (by rw [← Path.deg_single]; exact projMod_single_self (Path.single H.Q i) R.one)
          (ih (H.Q.gen i).src hrest)
      rw [h1, h2]

theorem dFree_homog {R : CommRingData} (H : FreeDgQuiver R) (hH : IsCellQuiver H)
    {x y : Fin H.Q.numObj} (n : Int) (u : FreeMod R (Path H.Q x y))
    (hu : projMod n u = u) : projMod (n + 1) (dFree H u) = dFree H u := by
  rw [← hu]
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path H.Q x y))
    (fun u => projMod (n + 1) (dFree H (projMod n u)))
    (fun u => dFree H (projMod n u))
  · intro a b; rw [projMod_add, dFree_add, projMod_add]
  · intro r a; rw [projMod_smul, dFree_smul, projMod_smul]
  · intro a b; rw [projMod_add, dFree_add]
  · intro r a; rw [projMod_smul, dFree_smul]
  · intro p
    rw [projMod_single]
    by_cases hp : p.deg = n
    · simp only [hp, ↓reduceIte, dFree_single]
      rw [← hp]
      exact dPathList_homog H hH x y p.val p.property
    · simp only [hp, ↓reduceIte, dFree_zero, projMod_zero]

theorem dPathList_append {R : CommRingData} (H : FreeDgQuiver R)
    {x y z : Fin H.Q.numObj} (p : Path H.Q y z) (q : Path H.Q x y) :
    dPathList H x z (p.val ++ q.val) (isValidPath_append H.Q p.val q.val p.property q.property) =
      FreeMod.add
        (pathComp (dPathList H y z p.val p.property) (FreeMod.single q R.one))
        (FreeMod.smul (signPow R p.deg)
          (pathComp (FreeMod.single p R.one) (dPathList H x y q.val q.property))) := by
  cases p with
  | mk l hp =>
    induction l generalizing z with
    | nil =>
        simp only [isValidPath, decide_eq_true_eq] at hp
        subst hp
        simp only [List.nil_append, dPathList, pathComp_zero_left, FreeMod.zero_add,
          Path.deg, listDeg, signPow_zero, FreeMod.one_smul]
        exact (pathComp_id_left _).symm
    | cons i rest ih =>
        have htgt : (H.Q.gen i).tgt = z := by
          simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
        have hrest : isValidPath H.Q y (H.Q.gen i).src rest = true := by
          simp only [isValidPath, Bool.and_eq_true] at hp; exact hp.2
        subst htgt
        simp only [List.cons_append, dPathList]
        have hih := ih hrest
        rw [hih, pathComp_add_right, pathComp_smul_right, FreeMod.smul_add,
            ← FreeMod.mul_smul, ← signPow_add,
            pathComp_add_left, pathComp_smul_left,
            pathComp_assoc, pathComp_assoc]
        have hcomp_rest_q :
            pathComp (FreeMod.single ⟨rest, hrest⟩ R.one) (FreeMod.single q R.one) =
              FreeMod.single ⟨rest ++ q.val, isValidPath_append H.Q rest q.val hrest q.property⟩ R.one := by
          rw [pathComp_single]; rfl
        have hcomp_i_rest :
            pathComp (FreeMod.single (Path.single H.Q i) R.one) (FreeMod.single ⟨rest, hrest⟩ R.one) =
              FreeMod.single ⟨i :: rest, hp⟩ R.one := by
          rw [pathComp_single]; rfl
        rw [hcomp_rest_q,
            ← pathComp_assoc (FreeMod.single (Path.single H.Q i) R.one) (FreeMod.single ⟨rest, hrest⟩ R.one),
            hcomp_i_rest, FreeMod.add_assoc]
        rfl

theorem dFree_comp {R : CommRingData} (H : FreeDgQuiver R)
    {x y z : Fin H.Q.numObj} (m : Int)
    (u : FreeMod R (Path H.Q y z)) (v : FreeMod R (Path H.Q x y))
    (hu : projMod m u = u) :
    dFree H (pathComp u v) =
      FreeMod.add (pathComp (dFree H u) v)
        (FreeMod.smul (signPow R m) (pathComp u (dFree H v))) := by
  rw [← hu]
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path H.Q x z))
    (fun u => dFree H (pathComp (projMod m u) v))
    (fun u => FreeMod.add (pathComp (dFree H (projMod m u)) v)
                (FreeMod.smul (signPow R m) (pathComp (projMod m u) (dFree H v))))
  · intro a b; rw [projMod_add, pathComp_add_left, dFree_add]
  · intro r a; rw [projMod_smul, pathComp_smul_left, dFree_smul]
  · intro a b
    rw [projMod_add, dFree_add, pathComp_add_left, pathComp_add_left, FreeMod.smul_add,
        FreeMod.add_assoc, ← FreeMod.add_assoc (pathComp (dFree H (projMod m b)) v),
        FreeMod.add_comm (pathComp (dFree H (projMod m b)) v),
        FreeMod.add_assoc, ← FreeMod.add_assoc]
  · intro r a
    dsimp [FreeMod.freeRMod]
    rw [projMod_smul, dFree_smul, pathComp_smul_left, pathComp_smul_left,
        ← FreeMod.mul_smul, R.mul_comm (signPow R m) r, FreeMod.mul_smul, FreeMod.smul_add]
  · intro p
    rw [projMod_single]
    by_cases hp : p.deg = m
    · simp only [hp, ↓reduceIte]
      apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path H.Q x z))
        (fun v => dFree H (pathComp (FreeMod.single p R.one) v))
        (fun v => FreeMod.add (pathComp (dFree H (FreeMod.single p R.one)) v)
                    (FreeMod.smul (signPow R m) (pathComp (FreeMod.single p R.one) (dFree H v))))
      · intro a b; rw [pathComp_add_right, dFree_add]
      · intro r a; rw [pathComp_smul_right, dFree_smul]
      · intro a b
        rw [dFree_add, pathComp_add_right, pathComp_add_right, FreeMod.smul_add,
            FreeMod.add_assoc, ← FreeMod.add_assoc (pathComp (dFree H (FreeMod.single p R.one)) b),
            FreeMod.add_comm (pathComp (dFree H (FreeMod.single p R.one)) b),
            FreeMod.add_assoc, ← FreeMod.add_assoc]
      · intro r a
        dsimp [FreeMod.freeRMod]
        rw [dFree_smul, pathComp_smul_right, pathComp_smul_right,
            ← FreeMod.mul_smul, R.mul_comm (signPow R m) r, FreeMod.mul_smul, FreeMod.smul_add]
      · intro q
        rw [pathComp_single, dFree_single, dFree_single, dFree_single, ← hp]
        exact dPathList_append H p q
    · simp only [hp, ↓reduceIte, pathComp_zero_left, dFree_zero, FreeMod.smul_zero, FreeMod.add_zero]

theorem dFree_dFree_path {R : CommRingData} (H : FreeDgQuiver R) (hH : IsCellQuiver H)
    (x y : Fin H.Q.numObj) (l : List (Fin H.Q.numGen)) (hvalid : isValidPath H.Q x y l = true) :
    dFree H (dPathList H x y l hvalid) = FreeMod.zero := by
  induction l generalizing y with
  | nil => rfl
  | cons i rest ih =>
      have htgt : (H.Q.gen i).tgt = y := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
      have hrest : isValidPath H.Q x (H.Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid; exact hvalid.2
      subst htgt
      dsimp [dPathList]
      rw [dFree_add, dFree_smul]
      have hterm1 := dFree_comp H ((H.Q.gen i).deg + 1) (H.bdry i)
        (FreeMod.single ⟨rest, hrest⟩ R.one) (hH.bdry_homog i)
      rw [hH.bdry_closed i, pathComp_zero_left, FreeMod.zero_add,
          signPow_add_one, dFree_single] at hterm1
      have hterm2 := dFree_comp H (H.Q.gen i).deg
        (FreeMod.single (Path.single H.Q i) R.one)
        (dPathList H x (H.Q.gen i).src rest hrest)
        (by rw [← Path.deg_single]; exact projMod_single_self (Path.single H.Q i) R.one)
      rw [dFree_gen, ih (H.Q.gen i).src hrest, pathComp_zero_right,
          FreeMod.smul_zero, FreeMod.add_zero] at hterm2
      rw [hterm1, hterm2, ← FreeMod.add_smul, R.add_left_neg]
      apply FreeMod.ext; intro p
      rw [FreeMod.eval_smul, FreeMod.eval_zero, r_zero_mul]

theorem dFree_dFree {R : CommRingData} (H : FreeDgQuiver R) (hH : IsCellQuiver H)
    {x y : Fin H.Q.numObj} (u : FreeMod R (Path H.Q x y)) :
    dFree H (dFree H u) = FreeMod.zero := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path H.Q x y))
    (fun u => dFree H (dFree H u)) (fun _ => FreeMod.zero)
  · intro a b; rw [dFree_add, dFree_add]
  · intro r a; rw [dFree_smul, dFree_smul]
  · intro _ _; exact (FreeMod.add_zero _).symm
  · intro r _; exact (FreeMod.smul_zero r).symm
  · intro p; rw [dFree_single]; exact dFree_dFree_path H hH x y p.val p.property

theorem isDgCat_freeDgQuiver {R : CommRingData} (H : FreeDgQuiver R) (hH : IsCellQuiver H) :
    IsDgCat H.toRawDgCat where
  add_assoc := FreeMod.add_assoc
  zero_add := FreeMod.zero_add
  add_zero := FreeMod.add_zero
  add_comm := FreeMod.add_comm
  add_left_neg := FreeMod.add_left_neg
  smul_add := FreeMod.smul_add
  add_smul := FreeMod.add_smul
  mul_smul := FreeMod.mul_smul
  one_smul := FreeMod.one_smul
  proj_add := projMod_add
  proj_smul := projMod_smul
  proj_idem := fun n f => by
    apply FreeMod.ext; intro p
    simp only [projMod, FreeMod.eval_filterBasis]
    split <;> simp [*]
  proj_orth := fun m n f hmn => by
    apply FreeMod.ext; intro p
    simp only [projMod, FreeMod.eval_filterBasis, FreeMod.eval_zero, decide_eq_true_eq]
    by_cases h1 : p.deg = m
    · simp only [h1, ↓reduceIte, hmn]
    · simp [h1]
  deg_ext := fun f g h => by
    apply FreeMod.ext; intro p
    have hp := congrArg (fun u => FreeMod.eval u p) (h p.deg)
    dsimp [projMod] at hp
    rw [FreeMod.eval_filterBasis, FreeMod.eval_filterBasis] at hp
    simp only [decide_true, ↓reduceIte] at hp
    exact hp
  comp_assoc := pathComp_assoc
  id_comp := pathComp_id_left
  comp_id := pathComp_id_right
  id_homog := fun x => projMod_single_self (Path.nil H.Q x) R.one
  comp_add_left := pathComp_add_left
  comp_add_right := pathComp_add_right
  comp_smul_left := pathComp_smul_left
  comp_smul_right := pathComp_smul_right
  comp_homog := fun m n f g hf hg => projMod_comp_single m n f g hf hg
  d_add := dFree_add H
  d_smul := dFree_smul H
  d_homog := fun n f hf => dFree_homog H hH n f hf
  d_comp := fun m f g hf => dFree_comp H m f g hf
  d_d := fun f => dFree_dFree H hH f

/-! ### Universal Extension of DG-Functors out of a Free DG-Quiver -/

def evalPathList {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R}
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    (x : Fin Q.numObj) :
    ∀ (y : Fin Q.numObj) (l : List (Fin Q.numGen)),
      isValidPath Q x y l = true → D.Hom (fobj x) (fobj y)
  | y, [], hvalid => by
      have hxy : x = y := by simp only [isValidPath, decide_eq_true_eq] at hvalid; exact hvalid
      subst hxy
      exact D.id (fobj x)
  | z, i :: rest, hvalid => by
      have htgt : (Q.gen i).tgt = z := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
      have hrest : isValidPath Q x (Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid; exact hvalid.2
      subst htgt
      exact D.comp (fgen i) (evalPathList fobj fgen x (Q.gen i).src rest hrest)

def evalFreeMod {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    {x y : Fin Q.numObj} (u : FreeMod R (Path Q x y)) : D.Hom (fobj x) (fobj y) :=
  FreeMod.liftMod (FreeMod.dgHomRMod hD (fobj x) (fobj y))
    (fun p => evalPathList fobj fgen x y p.val p.property) u

theorem evalPathList_append {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    {x y z : Fin Q.numObj} (p : Path Q y z) (q : Path Q x y) :
    evalPathList fobj fgen x z (p.val ++ q.val)
      (isValidPath_append Q p.val q.val p.property q.property) =
      D.comp (evalPathList fobj fgen y z p.val p.property)
             (evalPathList fobj fgen x y q.val q.property) := by
  cases p with
  | mk l hp =>
    induction l generalizing z with
    | nil =>
        simp only [isValidPath, decide_eq_true_eq] at hp
        subst hp
        simp only [List.nil_append, evalPathList]
        exact (hD.id_comp _).symm
    | cons i rest ih =>
        have htgt : (Q.gen i).tgt = z := by
          simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
        have hrest : isValidPath Q y (Q.gen i).src rest = true := by
          simp only [isValidPath, Bool.and_eq_true] at hp; exact hp.2
        subst htgt
        simp only [List.cons_append, evalPathList]
        rw [ih hrest, hD.comp_assoc]

theorem evalPathList_homog {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    (fgen_homog : ∀ i, D.IsHomog (Q.gen i).deg (fgen i))
    (x y : Fin Q.numObj) (l : List (Fin Q.numGen)) (hvalid : isValidPath Q x y l = true) :
    D.IsHomog (listDeg Q l) (evalPathList fobj fgen x y l hvalid) := by
  induction l generalizing y with
  | nil =>
      simp only [isValidPath, decide_eq_true_eq] at hvalid
      subst hvalid
      exact hD.id_homog (fobj x)
  | cons i rest ih =>
      have htgt : (Q.gen i).tgt = y := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
      have hrest : isValidPath Q x (Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid; exact hvalid.2
      subst htgt
      dsimp [evalPathList, listDeg]
      exact hD.comp_homog _ _ _ _ (fgen_homog i) (ih (Q.gen i).src hrest)

theorem evalFreeMod_comp {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    {x y z : Fin Q.numObj} (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) :
    evalFreeMod hD fobj fgen (pathComp u v) =
      D.comp (evalFreeMod hD fobj fgen u) (evalFreeMod hD fobj fgen v) := by
  apply FreeMod.liftMod_unique (FreeMod.dgHomRMod hD (fobj x) (fobj z))
    (fun u => evalFreeMod hD fobj fgen (pathComp u v))
    (fun u => D.comp (evalFreeMod hD fobj fgen u) (evalFreeMod hD fobj fgen v))
  · intro a b; rw [pathComp_add_left]; exact FreeMod.liftMod_add _ _ _ _
  · intro r a; rw [pathComp_smul_left]; exact FreeMod.liftMod_smul _ _ _ _
  · intro a b; dsimp [evalFreeMod]; rw [FreeMod.liftMod_add, hD.comp_add_left]
  · intro r a; dsimp [evalFreeMod]; rw [FreeMod.liftMod_smul, hD.comp_smul_left]
  · intro p
    apply FreeMod.liftMod_unique (FreeMod.dgHomRMod hD (fobj x) (fobj z))
      (fun v => evalFreeMod hD fobj fgen (pathComp (FreeMod.single p R.one) v))
      (fun v => D.comp (evalFreeMod hD fobj fgen (FreeMod.single p R.one)) (evalFreeMod hD fobj fgen v))
    · intro a b; rw [pathComp_add_right]; exact FreeMod.liftMod_add _ _ _ _
    · intro r a; rw [pathComp_smul_right]; exact FreeMod.liftMod_smul _ _ _ _
    · intro a b; dsimp [evalFreeMod]; rw [FreeMod.liftMod_add, hD.comp_add_right]
    · intro r a; dsimp [evalFreeMod]; rw [FreeMod.liftMod_smul, hD.comp_smul_right]
    · intro q
      rw [pathComp_single]
      dsimp [evalFreeMod]
      rw [FreeMod.liftMod_single_one, FreeMod.liftMod_single_one, FreeMod.liftMod_single_one]
      exact evalPathList_append hD fobj fgen p q

theorem evalFreeMod_proj {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    (fgen_homog : ∀ i, D.IsHomog (Q.gen i).deg (fgen i))
    {x y : Fin Q.numObj} (n : Int) (u : FreeMod R (Path Q x y)) :
    evalFreeMod hD fobj fgen (projMod n u) = D.proj n (evalFreeMod hD fobj fgen u) := by
  apply FreeMod.liftMod_unique (FreeMod.dgHomRMod hD (fobj x) (fobj y))
    (fun u => evalFreeMod hD fobj fgen (projMod n u))
    (fun u => D.proj n (evalFreeMod hD fobj fgen u))
  · intro a b; rw [projMod_add]; exact FreeMod.liftMod_add _ _ _ _
  · intro r a; rw [projMod_smul]; exact FreeMod.liftMod_smul _ _ _ _
  · intro a b; dsimp [evalFreeMod]; rw [FreeMod.liftMod_add, hD.proj_add]
  · intro r a; dsimp [evalFreeMod]; rw [FreeMod.liftMod_smul, hD.proj_smul]
  · intro p
    rw [projMod_single]
    by_cases hp : p.deg = n
    · simp only [hp, ↓reduceIte, evalFreeMod, FreeMod.liftMod_single_one]
      have hh := evalPathList_homog hD fobj fgen fgen_homog x y p.val p.property
      dsimp [Path.deg] at hp
      rw [hp] at hh
      exact hh.symm
    · simp only [hp, ↓reduceIte, evalFreeMod, FreeMod.liftMod_zero, FreeMod.liftMod_single_one]
      have hh := evalPathList_homog hD fobj fgen fgen_homog x y p.val p.property
      dsimp [RawDgCat.IsHomog] at hh
      rw [← hh]
      exact (hD.proj_orth n p.deg _ (fun h => hp h.symm)).symm

theorem evalPathList_d {R : CommRingData} (H : FreeDgQuiver R) {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin H.Q.numObj → D.Obj)
    (fgen : ∀ i : Fin H.Q.numGen, D.Hom (fobj (H.Q.gen i).src) (fobj (H.Q.gen i).tgt))
    (fgen_homog : ∀ i, D.IsHomog (H.Q.gen i).deg (fgen i))
    (fgen_d : ∀ i, D.d (fgen i) = evalFreeMod hD fobj fgen (H.bdry i))
    (x y : Fin H.Q.numObj) (l : List (Fin H.Q.numGen)) (hvalid : isValidPath H.Q x y l = true) :
    evalFreeMod hD fobj fgen (dPathList H x y l hvalid) =
      D.d (evalPathList fobj fgen x y l hvalid) := by
  induction l generalizing y with
  | nil =>
      simp only [isValidPath, decide_eq_true_eq] at hvalid
      subst hvalid
      dsimp [dPathList, evalPathList, evalFreeMod]
      rw [FreeMod.liftMod_zero, dg_d_id hD]
  | cons i rest ih =>
      have htgt : (H.Q.gen i).tgt = y := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
      have hrest : isValidPath H.Q x (H.Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid; exact hvalid.2
      subst htgt
      dsimp [dPathList, evalPathList, evalFreeMod]
      rw [FreeMod.liftMod_add, FreeMod.liftMod_smul]
      change D.add (evalFreeMod hD fobj fgen (pathComp (H.bdry i) (FreeMod.single ⟨rest, hrest⟩ R.one)))
        (D.smul (signPow R (H.Q.gen i).deg)
          (evalFreeMod hD fobj fgen (pathComp (FreeMod.single (Path.single H.Q i) R.one)
            (dPathList H x (H.Q.gen i).src rest hrest)))) = _
      rw [evalFreeMod_comp, evalFreeMod_comp, ih (H.Q.gen i).src hrest,
          hD.d_comp (H.Q.gen i).deg (fgen i) _ (fgen_homog i), fgen_d i]
      have h1 : evalFreeMod hD fobj fgen (FreeMod.single ⟨rest, hrest⟩ R.one) =
          evalPathList fobj fgen x (H.Q.gen i).src rest hrest :=
        FreeMod.liftMod_single_one _ _ _
      have h2 : evalFreeMod hD fobj fgen (FreeMod.single (Path.single H.Q i) R.one) = fgen i := by
        dsimp [evalFreeMod]
        rw [FreeMod.liftMod_single_one]
        dsimp [Path.single, evalPathList]
        exact hD.comp_id (fgen i)
      rw [h1, h2]

def mkQuiverFunctor {R : CommRingData} (H : FreeDgQuiver R) {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin H.Q.numObj → D.Obj)
    (fgen : ∀ i : Fin H.Q.numGen, D.Hom (fobj (H.Q.gen i).src) (fobj (H.Q.gen i).tgt))
    (fgen_homog : ∀ i, D.IsHomog (H.Q.gen i).deg (fgen i))
    (fgen_d : ∀ i, D.d (fgen i) = evalFreeMod hD fobj fgen (H.bdry i)) :
    DgFunctor H.toRawDgCat D :=
  ⟨{ obj := fobj, map := evalFreeMod hD fobj fgen }, {
    map_add := fun u v => FreeMod.liftMod_add _ _ u v
    map_smul := fun r u => FreeMod.liftMod_smul _ _ r u
    map_proj := fun n u => evalFreeMod_proj hD fobj fgen fgen_homog n u
    map_id := fun x => by
      dsimp [evalFreeMod]; rw [FreeMod.liftMod_single_one]; rfl
    map_comp := fun u v => evalFreeMod_comp hD fobj fgen u v
    map_d := fun u => by
      apply FreeMod.liftMod_unique (FreeMod.dgHomRMod hD (fobj _) (fobj _))
        (fun u => evalFreeMod hD fobj fgen (dFree H u))
        (fun u => D.d (evalFreeMod hD fobj fgen u))
      · intro a b; rw [dFree_add]; exact FreeMod.liftMod_add _ _ _ _
      · intro r a; rw [dFree_smul]; exact FreeMod.liftMod_smul _ _ _ _
      · intro a b; dsimp [evalFreeMod]; rw [FreeMod.liftMod_add, hD.d_add]
      · intro r a; dsimp [evalFreeMod]; rw [FreeMod.liftMod_smul, hD.d_smul]
      · intro p
        rw [dFree_single]
        dsimp [evalFreeMod]
        rw [FreeMod.liftMod_single_one]
        exact evalPathList_d H hD fobj fgen fgen_homog fgen_d _ _ p.val p.property
  }⟩

theorem mkQuiverFunctor_gen {R : CommRingData} (H : FreeDgQuiver R) {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin H.Q.numObj → D.Obj)
    (fgen : ∀ i : Fin H.Q.numGen, D.Hom (fobj (H.Q.gen i).src) (fobj (H.Q.gen i).tgt))
    (fgen_homog : ∀ i, D.IsHomog (H.Q.gen i).deg (fgen i))
    (fgen_d : ∀ i, D.d (fgen i) = evalFreeMod hD fobj fgen (H.bdry i))
    (i : Fin H.Q.numGen) :
    (mkQuiverFunctor H hD fobj fgen fgen_homog fgen_d).val.map
      (FreeMod.single (Path.single H.Q i) R.one) = fgen i := by
  dsimp [mkQuiverFunctor, evalFreeMod]
  rw [FreeMod.liftMod_single_one]
  dsimp [Path.single, evalPathList]
  exact hD.comp_id (fgen i)

theorem dgFunctor_eq_evalFreeMod {R : CommRingData} (H : FreeDgQuiver R) {D : RawDgCat R}
    (hD : IsDgCat D) (F : DgFunctor H.toRawDgCat D) {x y : Fin H.Q.numObj}
    (u : FreeMod R (Path H.Q x y)) :
    F.val.map u = evalFreeMod hD F.val.obj
      (fun i => F.val.map (FreeMod.single (Path.single H.Q i) R.one)) u := by
  apply FreeMod.liftMod_unique (FreeMod.dgHomRMod hD (F.val.obj x) (F.val.obj y))
    (fun u => F.val.map u)
    (fun u => evalFreeMod hD F.val.obj
      (fun i => F.val.map (FreeMod.single (Path.single H.Q i) R.one)) u)
  · exact F.property.map_add
  · exact F.property.map_smul
  · intro a b; exact FreeMod.liftMod_add _ _ a b
  · intro r a; exact FreeMod.liftMod_smul _ _ r a
  · intro p
    dsimp [evalFreeMod]
    rw [FreeMod.liftMod_single_one]
    clear u
    cases p with
    | mk l hp =>
      induction l generalizing y with
      | nil =>
          simp only [isValidPath, decide_eq_true_eq] at hp
          subst hp
          exact F.property.map_id x
      | cons i rest ih =>
          have htgt : (H.Q.gen i).tgt = y := by
            simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
          have hrest : isValidPath H.Q x (H.Q.gen i).src rest = true := by
            simp only [isValidPath, Bool.and_eq_true] at hp; exact hp.2
          subst htgt
          have hsplit : FreeMod.single (⟨i :: rest, hp⟩ : Path H.Q x (H.Q.gen i).tgt) R.one =
              pathComp (FreeMod.single (Path.single H.Q i) R.one)
                       (FreeMod.single (⟨rest, hrest⟩ : Path H.Q x (H.Q.gen i).src) R.one) := by
            rw [pathComp_single]; rfl
          rw [hsplit]
          have hF := F.property.map_comp
            (FreeMod.single (Path.single H.Q i) R.one)
            (FreeMod.single ⟨rest, hrest⟩ R.one)
          dsimp [FreeDgQuiver.toRawDgCat] at hF
          rw [hF, ih hrest]
          rfl

theorem quiverFunctor_ext {R : CommRingData} (H : FreeDgQuiver R) {D : RawDgCat R} (hD : IsDgCat D)
    {F G : DgFunctor H.toRawDgCat D}
    (hobj : F.val.obj = G.val.obj)
    (hgen : ∀ i : Fin H.Q.numGen,
      HEq (F.val.map (FreeMod.single (Path.single H.Q i) R.one))
          (G.val.map (FreeMod.single (Path.single H.Q i) R.one))) :
    F = G := by
  apply dgFunctor_ext hobj
  intro x y u
  rw [dgFunctor_eq_evalFreeMod H hD F u, dgFunctor_eq_evalFreeMod H hD G u]
  cases F with
  | mk Fv Fp =>
    cases G with
    | mk Gv Gp =>
      cases Fv with
      | mk Fo Fm =>
        cases Gv with
        | mk Go Gm =>
          dsimp at hobj hgen ⊢
          subst hobj
          apply heq_of_eq
          have hfun : (fun i => Fm (FreeMod.single (Path.single H.Q i) R.one)) =
                      (fun i => Gm (FreeMod.single (Path.single H.Q i) R.one)) := by
            funext i; exact eq_of_heq (hgen i)
          rw [hfun]

end FreeDgQuivers

/-! ### Section 5: Concrete Pushout Realizations (`empty`, `attachObj`, `attachMor`) -/

section ConcretePushouts

/-! #### 5.0 Dependent Hom Transport Helpers -/

def castHom {R : CommRingData} {D : RawDgCat R} {a a' b b' : D.Obj}
    (ha : a = a') (hb : b = b') (f : D.Hom a b) : D.Hom a' b' :=
  ha ▸ hb ▸ f

theorem castHom_heq {R : CommRingData} {D : RawDgCat R} {a a' b b' : D.Obj}
    (ha : a = a') (hb : b = b') (f : D.Hom a b) :
    HEq (castHom ha hb f) f := by
  subst ha; subst hb; rfl

theorem castHom_proj {R : CommRingData} {D : RawDgCat R} {a a' b b' : D.Obj}
    (ha : a = a') (hb : b = b') (n : Int) (f : D.Hom a b) :
    D.proj n (castHom ha hb f) = castHom ha hb (D.proj n f) := by
  subst ha; subst hb; rfl

theorem castHom_d {R : CommRingData} {D : RawDgCat R} {a a' b b' : D.Obj}
    (ha : a = a') (hb : b = b') (f : D.Hom a b) :
    D.d (castHom ha hb f) = castHom ha hb (D.d f) := by
  subst ha; subst hb; rfl

theorem castHom_id {R : CommRingData} {D : RawDgCat R} {a a' : D.Obj}
    (ha : a = a') :
    castHom ha ha (D.id a) = D.id a' := by
  subst ha; rfl

/-! #### 5.1 Initial (Empty) DG-Quiver -/

abbrev emptyQuiver (R : CommRingData) : FreeDgQuiver R where
  Q := { numObj := 0, numGen := 0, gen := fun i => Fin.elim0 i }
  bdry := fun i => Fin.elim0 i

theorem isCellQuiver_emptyQuiver (R : CommRingData) : IsCellQuiver (emptyQuiver R) where
  bdry_homog := fun i => Fin.elim0 i
  bdry_closed := fun i => Fin.elim0 i

theorem isInitialDgCat_emptyQuiver (R : CommRingData) :
    IsInitialDgCat (emptyQuiver R).toRawDgCat := by
  refine ⟨fun x => Fin.elim0 x, fun D hD => ?_⟩
  refine ⟨mkQuiverFunctor (emptyQuiver R) hD
    (fun x => Fin.elim0 x) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i), fun G => ?_⟩
  apply quiverFunctor_ext (emptyQuiver R) hD
  · funext x; exact Fin.elim0 x
  · intro i; exact Fin.elim0 i

/-! #### 5.2 Attaching One Object (`Q : empty -> A`) -/

abbrev liftGenObj {n : Nat} (g : GenSpec n) : GenSpec (n + 1) :=
  ⟨g.src.castSucc, g.tgt.castSucc, g.deg⟩

abbrev attachObjGrQuiver (Q : GrQuiver) : GrQuiver where
  numObj := Q.numObj + 1
  numGen := Q.numGen
  gen := fun i => liftGenObj (Q.gen i)

theorem isValidPath_liftObj (Q : GrQuiver) {x y : Fin Q.numObj}
    (l : List (Fin Q.numGen)) (h : isValidPath Q x y l = true) :
    isValidPath (attachObjGrQuiver Q) x.castSucc y.castSucc l = true := by
  induction l generalizing y with
  | nil =>
      simp only [isValidPath, decide_eq_true_eq] at h
      subst h
      simp only [isValidPath, decide_eq_true_eq]
  | cons i rest ih =>
      simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [isValidPath, Bool.and_eq_true]
      exact ⟨decide_eq_true (congrArg Fin.castSucc h.1), ih h.2⟩

def embedPathObj {Q : GrQuiver} {x y : Fin Q.numObj} (p : Path Q x y) :
    Path (attachObjGrQuiver Q) x.castSucc y.castSucc :=
  ⟨p.val, isValidPath_liftObj Q p.val p.property⟩

theorem embedPathObj_deg {Q : GrQuiver} {x y : Fin Q.numObj} (p : Path Q x y) :
    (embedPathObj p).deg = p.deg := by
  cases p with
  | mk l hp =>
    dsimp [embedPathObj, Path.deg]
    clear hp
    induction l with
    | nil => rfl
    | cons i rest ih => dsimp [listDeg, liftGenObj]; rw [ih]

theorem embedPathObj_append {Q : GrQuiver} {x y z : Fin Q.numObj}
    (p : Path Q y z) (q : Path Q x y) :
    embedPathObj (p.append q) = (embedPathObj p).append (embedPathObj q) := rfl

def embedModObj {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (u : FreeMod R (Path Q x y)) :
    FreeMod R (Path (attachObjGrQuiver Q) x.castSucc y.castSucc) :=
  FreeMod.liftLinear (fun p => FreeMod.single (embedPathObj p) R.one) u

theorem embedModObj_add {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (u v : FreeMod R (Path Q x y)) :
    embedModObj (FreeMod.add u v) = FreeMod.add (embedModObj u) (embedModObj v) :=
  FreeMod.liftMod_add _ _ u v

theorem embedModObj_smul {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (r : R.Carrier) (u : FreeMod R (Path Q x y)) :
    embedModObj (FreeMod.smul r u) = FreeMod.smul r (embedModObj u) :=
  FreeMod.liftMod_smul _ _ r u

theorem embedModObj_zero {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj} :
    embedModObj (FreeMod.zero : FreeMod R (Path Q x y)) = FreeMod.zero := rfl

theorem embedModObj_single {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (p : Path Q x y) :
    embedModObj (FreeMod.single p R.one : FreeMod R (Path Q x y)) =
      FreeMod.single (embedPathObj p) R.one := by
  dsimp [embedModObj, FreeMod.liftLinear]
  exact FreeMod.liftMod_single_one _ _ p

theorem embedModObj_proj {R : CommRingData} {Q : GrQuiver} {x y : Fin Q.numObj}
    (n : Int) (u : FreeMod R (Path Q x y)) :
    embedModObj (projMod n u) = projMod n (embedModObj u) := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path (attachObjGrQuiver Q) x.castSucc y.castSucc))
    (fun u => embedModObj (projMod n u)) (fun u => projMod n (embedModObj u))
  · intro a b; rw [projMod_add, embedModObj_add]
  · intro r a; rw [projMod_smul, embedModObj_smul]
  · intro a b; rw [embedModObj_add, projMod_add]
  · intro r a; rw [embedModObj_smul, projMod_smul]
  · intro p
    rw [projMod_single, embedModObj_single, projMod_single, embedPathObj_deg]
    by_cases hp : p.deg = n
    · simp only [hp, ↓reduceIte, embedModObj_single]
    · simp only [hp, ↓reduceIte, embedModObj_zero]

theorem embedModObj_comp {R : CommRingData} {Q : GrQuiver} {x y z : Fin Q.numObj}
    (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) :
    embedModObj (pathComp u v) = pathComp (embedModObj u) (embedModObj v) := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path (attachObjGrQuiver Q) x.castSucc z.castSucc))
    (fun u => embedModObj (pathComp u v)) (fun u => pathComp (embedModObj u) (embedModObj v))
  · intro a b; rw [pathComp_add_left, embedModObj_add]
  · intro r a; rw [pathComp_smul_left, embedModObj_smul]
  · intro a b; rw [embedModObj_add, pathComp_add_left]
  · intro r a; rw [embedModObj_smul, pathComp_smul_left]
  · intro p
    apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path (attachObjGrQuiver Q) x.castSucc z.castSucc))
      (fun v => embedModObj (pathComp (FreeMod.single p R.one) v))
      (fun v => pathComp (embedModObj (FreeMod.single p R.one)) (embedModObj v))
    · intro a b; rw [pathComp_add_right, embedModObj_add]
    · intro r a; rw [pathComp_smul_right, embedModObj_smul]
    · intro a b; rw [embedModObj_add, pathComp_add_right]
    · intro r a; rw [embedModObj_smul, pathComp_smul_right]
    · intro q
      rw [pathComp_single, embedModObj_single, embedModObj_single, embedModObj_single,
          pathComp_single, embedPathObj_append]

abbrev attachObjQuiver {R : CommRingData} (H : FreeDgQuiver R) : FreeDgQuiver R where
  Q := attachObjGrQuiver H.Q
  bdry := fun i => embedModObj (H.bdry i)

theorem embedModObj_dPathList {R : CommRingData} (H : FreeDgQuiver R)
    (x y : Fin H.Q.numObj) (l : List (Fin H.Q.numGen)) (hvalid : isValidPath H.Q x y l = true) :
    embedModObj (dPathList H x y l hvalid) =
      dPathList (attachObjQuiver H) x.castSucc y.castSucc l (isValidPath_liftObj H.Q l hvalid) := by
  induction l generalizing y with
  | nil => rfl
  | cons i rest ih =>
      have htgt : (H.Q.gen i).tgt = y := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
      have hrest : isValidPath H.Q x (H.Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid; exact hvalid.2
      subst htgt
      dsimp [dPathList]
      rw [embedModObj_add, embedModObj_smul, embedModObj_comp, embedModObj_comp,
          ih (H.Q.gen i).src hrest, embedModObj_single, embedModObj_single]
      rfl

theorem embedModObj_dFree {R : CommRingData} (H : FreeDgQuiver R)
    {x y : Fin H.Q.numObj} (u : FreeMod R (Path H.Q x y)) :
    embedModObj (dFree H u) = dFree (attachObjQuiver H) (embedModObj u) := by
  apply FreeMod.liftMod_unique
    (FreeMod.freeRMod R (Path (attachObjGrQuiver H.Q) x.castSucc y.castSucc))
    (fun u => embedModObj (dFree H u))
    (fun u => dFree (attachObjQuiver H) (embedModObj u))
  · intro a b; rw [dFree_add, embedModObj_add]
  · intro r a; rw [dFree_smul, embedModObj_smul]
  · intro a b; rw [embedModObj_add, dFree_add]
  · intro r a; rw [embedModObj_smul, dFree_smul]
  · intro p
    rw [dFree_single, embedModObj_single, dFree_single]
    exact embedModObj_dPathList H x y p.val p.property

theorem isCellQuiver_attachObjQuiver {R : CommRingData} (H : FreeDgQuiver R) (hH : IsCellQuiver H) :
    IsCellQuiver (attachObjQuiver H) where
  bdry_homog := fun i => by
    change projMod ((H.Q.gen i).deg + 1) (embedModObj (H.bdry i)) = embedModObj (H.bdry i)
    rw [← embedModObj_proj, hH.bdry_homog i]
  bdry_closed := fun i => by
    change dFree (attachObjQuiver H) (embedModObj (H.bdry i)) = FreeMod.zero
    rw [← embedModObj_dFree, hH.bdry_closed i]
    rfl

def attachObjInclFunctor {R : CommRingData} (H : FreeDgQuiver R) :
    DgFunctor H.toRawDgCat (attachObjQuiver H).toRawDgCat :=
  ⟨{ obj := Fin.castSucc, map := embedModObj }, {
    map_add := embedModObj_add
    map_smul := embedModObj_smul
    map_proj := embedModObj_proj
    map_id := fun x => by
      change embedModObj (FreeMod.single (Path.nil H.Q x) R.one) =
        FreeMod.single (Path.nil (attachObjGrQuiver H.Q) x.castSucc) R.one
      rw [embedModObj_single]; rfl
    map_comp := embedModObj_comp
    map_d := embedModObj_dFree H
  }⟩

theorem evalFreeMod_embedModObj {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin (Q.numObj + 1) → D.Obj)
    (fgen : ∀ i : Fin Q.numGen,
      D.Hom (fobj (Q.gen i).src.castSucc) (fobj (Q.gen i).tgt.castSucc))
    {x y : Fin Q.numObj} (u : FreeMod R (Path Q x y)) :
    evalFreeMod hD fobj fgen (embedModObj u) =
      evalFreeMod hD (fun z => fobj z.castSucc) fgen u := by
  apply FreeMod.liftMod_unique (FreeMod.dgHomRMod hD (fobj x.castSucc) (fobj y.castSucc))
    (fun u => evalFreeMod hD fobj fgen (embedModObj u))
    (fun u => evalFreeMod hD (fun z => fobj z.castSucc) fgen u)
  · intro a b; rw [embedModObj_add]; exact FreeMod.liftMod_add _ _ _ _
  · intro r a; rw [embedModObj_smul]; exact FreeMod.liftMod_smul _ _ _ _
  · intro a b; exact FreeMod.liftMod_add _ _ _ _
  · intro r a; exact FreeMod.liftMod_smul _ _ _ _
  · intro p
    clear u
    rw [embedModObj_single]
    dsimp [evalFreeMod]
    rw [FreeMod.liftMod_single_one, FreeMod.liftMod_single_one]
    cases p with
    | mk l hp =>
      dsimp [embedPathObj]
      induction l generalizing y with
      | nil =>
          simp only [isValidPath, decide_eq_true_eq] at hp
          subst hp
          rfl
      | cons i rest ih =>
          have htgt : (Q.gen i).tgt = y := by
            simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
          have hrest : isValidPath Q x (Q.gen i).src rest = true := by
            simp only [isValidPath, Bool.and_eq_true] at hp; exact hp.2
          subst htgt
          dsimp [evalPathList]
          rw [ih hrest]

theorem evalFreeMod_heq {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    {fobj gobj : Fin Q.numObj → D.Obj}
    {fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt)}
    {ggen : ∀ i : Fin Q.numGen, D.Hom (gobj (Q.gen i).src) (gobj (Q.gen i).tgt)}
    (hobj : fobj = gobj)
    (hgen : ∀ i, HEq (fgen i) (ggen i))
    {x y : Fin Q.numObj} (u : FreeMod R (Path Q x y)) :
    HEq (evalFreeMod hD fobj fgen u) (evalFreeMod hD gobj ggen u) := by
  subst hobj
  have hfun : fgen = ggen := by funext i; exact eq_of_heq (hgen i)
  subst hfun
  rfl

theorem isAttachObjPushout_attachObjQuiver {R : CommRingData} (H : FreeDgQuiver R) :
    IsAttachObjPushout H.toRawDgCat (attachObjQuiver H).toRawDgCat
      (attachObjInclFunctor H) (Fin.last H.Q.numObj) := by
  intro D hD
  let toF : DgFunctor (attachObjQuiver H).toRawDgCat D → DgFunctor H.toRawDgCat D × D.Obj :=
    fun F => (compDgFunctor F (attachObjInclFunctor H), F.val.obj (Fin.last H.Q.numObj))
  let invF : DgFunctor H.toRawDgCat D × D.Obj → DgFunctor (attachObjQuiver H).toRawDgCat D :=
    fun ⟨F, d₀⟩ =>
      let fobj : Fin (H.Q.numObj + 1) → D.Obj := Fin.lastCases d₀ F.val.obj
      let fgen : ∀ i : Fin (attachObjQuiver H).Q.numGen,
          D.Hom (fobj ((attachObjQuiver H).Q.gen i).src) (fobj ((attachObjQuiver H).Q.gen i).tgt) :=
        fun i =>
          castHom
            (by simp [fobj])
            (by simp [fobj])
            (F.val.map (FreeMod.single (Path.single H.Q i) R.one))
      have hfgen_homog : ∀ i, D.IsHomog ((attachObjQuiver H).Q.gen i).deg (fgen i) := by
        intro i
        dsimp [fgen, RawDgCat.IsHomog]
        rw [castHom_proj]
        congr 1
        rw [← F.property.map_proj]
        have hp : H.toRawDgCat.proj (H.Q.gen i).deg (FreeMod.single (Path.single H.Q i) R.one) =
            FreeMod.single (Path.single H.Q i) R.one := by
          dsimp [FreeDgQuiver.toRawDgCat]; rw [← Path.deg_single]; exact projMod_single_self _ _
        rw [hp]
      have hfgen_d : ∀ i, D.d (fgen i) = evalFreeMod hD fobj fgen ((attachObjQuiver H).bdry i) := by
        intro i
        rw [evalFreeMod_embedModObj hD fobj fgen (H.bdry i)]
        have hbase : (fun z => fobj z.castSucc) = F.val.obj := by
          funext z; exact Fin.lastCases_castSucc z
        have hFgen : ∀ j, HEq (fgen j) (F.val.map (FreeMod.single (Path.single H.Q j) R.one)) :=
          fun j => castHom_heq _ _ _
        have heval : HEq (evalFreeMod hD (fun z => fobj z.castSucc) fgen (H.bdry i))
            (F.val.map (H.bdry i)) := by
          rw [dgFunctor_eq_evalFreeMod H hD F (H.bdry i)]
          exact evalFreeMod_heq hD hbase hFgen (H.bdry i)
        have hd : H.toRawDgCat.d (FreeMod.single (Path.single H.Q i) R.one) = H.bdry i :=
          dFree_gen H i
        have hdd : HEq (D.d (fgen i)) (F.val.map (H.bdry i)) := by
          dsimp [fgen]
          rw [castHom_d, ← F.property.map_d, hd]
          exact castHom_heq _ _ _
        exact eq_of_heq (hdd.trans heval.symm)
      mkQuiverFunctor (attachObjQuiver H) hD fobj fgen hfgen_homog hfgen_d
  refine ⟨⟨toF, invF, ?_, ?_⟩, fun _ => rfl⟩
  · intro F
    apply quiverFunctor_ext (attachObjQuiver H) hD
    · funext x
      refine Fin.lastCases ?_ ?_ x
      · simp [invF, toF, mkQuiverFunctor]
      · intro j; simp [invF, toF, mkQuiverFunctor, compDgFunctor, compRawDgFunctor, attachObjInclFunctor]
    · intro i
      dsimp [invF, toF]
      rw [mkQuiverFunctor_gen]
      refine (castHom_heq _ _ _).trans ?_
      dsimp [compDgFunctor, compRawDgFunctor, attachObjInclFunctor]
      rw [embedModObj_single]
      rfl
  · intro ⟨F, d₀⟩
    apply Prod.ext
    · apply quiverFunctor_ext H hD
      · funext x; simp [invF, toF, mkQuiverFunctor, compDgFunctor, compRawDgFunctor, attachObjInclFunctor]
      · intro i
        dsimp [invF, toF, compDgFunctor, compRawDgFunctor, attachObjInclFunctor]
        rw [embedModObj_single]
        change HEq ((mkQuiverFunctor (attachObjQuiver H) hD _ _ _ _).val.map
          (FreeMod.single (Path.single (attachObjQuiver H).Q i) R.one)) _
        rw [mkQuiverFunctor_gen]
        exact castHom_heq _ _ _
    · simp [invF, toF, mkQuiverFunctor]

/-! #### 5.3 Attaching One Morphism Cell (`P(deg + 1) : S(deg + 1) -> D(deg + 1)`) -/

abbrev attachMorGrQuiver (Q : GrQuiver) (src tgt : Fin Q.numObj) (deg : Int) : GrQuiver where
  numObj := Q.numObj
  numGen := Q.numGen + 1
  gen := Fin.lastCases ⟨src, tgt, deg⟩ Q.gen

theorem isValidPath_liftMor (Q : GrQuiver) (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (l : List (Fin Q.numGen)) (h : isValidPath Q x y l = true) :
    isValidPath (attachMorGrQuiver Q src tgt deg) x y (l.map Fin.castSucc) = true := by
  induction l generalizing y with
  | nil =>
      simp only [isValidPath, decide_eq_true_eq] at h
      subst h
      simp only [List.map_nil, isValidPath, decide_eq_true_eq]
  | cons i rest ih =>
      simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, isValidPath, Fin.lastCases_castSucc, Bool.and_eq_true]
      exact ⟨decide_eq_true h.1, ih h.2⟩

def embedPathMor {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (p : Path Q x y) :
    Path (attachMorGrQuiver Q src tgt deg) x y :=
  ⟨p.val.map Fin.castSucc, isValidPath_liftMor Q src tgt deg p.val p.property⟩

theorem embedPathMor_deg {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (p : Path Q x y) :
    (embedPathMor src tgt deg p).deg = p.deg := by
  cases p with
  | mk l hp =>
    dsimp [embedPathMor, Path.deg]
    clear hp
    induction l with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.map_cons, listDeg, Fin.lastCases_castSucc]
        rw [ih]

theorem embedPathMor_append {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y z : Fin Q.numObj} (p : Path Q y z) (q : Path Q x y) :
    embedPathMor src tgt deg (p.append q) =
      (embedPathMor src tgt deg p).append (embedPathMor src tgt deg q) := by
  apply Subtype.ext
  exact List.map_append

def embedModMor {R : CommRingData} {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (u : FreeMod R (Path Q x y)) :
    FreeMod R (Path (attachMorGrQuiver Q src tgt deg) x y) :=
  FreeMod.liftLinear (fun p => FreeMod.single (embedPathMor src tgt deg p) R.one) u

theorem embedModMor_add {R : CommRingData} {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (u v : FreeMod R (Path Q x y)) :
    embedModMor src tgt deg (FreeMod.add u v) =
      FreeMod.add (embedModMor src tgt deg u) (embedModMor src tgt deg v) :=
  FreeMod.liftMod_add _ _ u v

theorem embedModMor_smul {R : CommRingData} {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (r : R.Carrier) (u : FreeMod R (Path Q x y)) :
    embedModMor src tgt deg (FreeMod.smul r u) = FreeMod.smul r (embedModMor src tgt deg u) :=
  FreeMod.liftMod_smul _ _ r u

theorem embedModMor_zero {R : CommRingData} {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} :
    embedModMor src tgt deg (FreeMod.zero : FreeMod R (Path Q x y)) = FreeMod.zero := rfl

theorem embedModMor_single {R : CommRingData} {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (p : Path Q x y) :
    embedModMor src tgt deg (FreeMod.single p R.one : FreeMod R (Path Q x y)) =
      FreeMod.single (embedPathMor src tgt deg p) R.one := by
  dsimp [embedModMor, FreeMod.liftLinear]
  exact FreeMod.liftMod_single_one _ _ p

theorem embedModMor_proj {R : CommRingData} {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y : Fin Q.numObj} (n : Int) (u : FreeMod R (Path Q x y)) :
    embedModMor src tgt deg (projMod n u) = projMod n (embedModMor src tgt deg u) := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path (attachMorGrQuiver Q src tgt deg) x y))
    (fun u => embedModMor src tgt deg (projMod n u))
    (fun u => projMod n (embedModMor src tgt deg u))
  · intro a b; rw [projMod_add, embedModMor_add]
  · intro r a; rw [projMod_smul, embedModMor_smul]
  · intro a b; rw [embedModMor_add, projMod_add]
  · intro r a; rw [embedModMor_smul, projMod_smul]
  · intro p
    rw [projMod_single, embedModMor_single, projMod_single, embedPathMor_deg]
    by_cases hp : p.deg = n
    · simp only [hp, ↓reduceIte, embedModMor_single]
    · simp only [hp, ↓reduceIte, embedModMor_zero]

theorem embedModMor_comp {R : CommRingData} {Q : GrQuiver} (src tgt : Fin Q.numObj) (deg : Int)
    {x y z : Fin Q.numObj} (u : FreeMod R (Path Q y z)) (v : FreeMod R (Path Q x y)) :
    embedModMor src tgt deg (pathComp u v) =
      pathComp (embedModMor src tgt deg u) (embedModMor src tgt deg v) := by
  apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path (attachMorGrQuiver Q src tgt deg) x z))
    (fun u => embedModMor src tgt deg (pathComp u v))
    (fun u => pathComp (embedModMor src tgt deg u) (embedModMor src tgt deg v))
  · intro a b; rw [pathComp_add_left, embedModMor_add]
  · intro r a; rw [pathComp_smul_left, embedModMor_smul]
  · intro a b; rw [embedModMor_add, pathComp_add_left]
  · intro r a; rw [embedModMor_smul, pathComp_smul_left]
  · intro p
    apply FreeMod.liftMod_unique (FreeMod.freeRMod R (Path (attachMorGrQuiver Q src tgt deg) x z))
      (fun v => embedModMor src tgt deg (pathComp (FreeMod.single p R.one) v))
      (fun v => pathComp (embedModMor src tgt deg (FreeMod.single p R.one)) (embedModMor src tgt deg v))
    · intro a b; rw [pathComp_add_right, embedModMor_add]
    · intro r a; rw [pathComp_smul_right, embedModMor_smul]
    · intro a b; rw [embedModMor_add, pathComp_add_right]
    · intro r a; rw [embedModMor_smul, pathComp_smul_right]
    · intro q
      rw [pathComp_single, embedModMor_single, embedModMor_single, embedModMor_single,
          pathComp_single, embedPathMor_append]

abbrev attachMorQuiver {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt)) :
    FreeDgQuiver R where
  Q := attachMorGrQuiver H.Q src tgt deg
  bdry := fun i =>
    Fin.lastCases
      (motive := fun k => FreeMod R (Path (attachMorGrQuiver H.Q src tgt deg)
        ((attachMorGrQuiver H.Q src tgt deg).gen k).src
        ((attachMorGrQuiver H.Q src tgt deg).gen k).tgt))
      (cast (by simp [attachMorGrQuiver]) (embedModMor src tgt deg z))
      (fun j => cast (by simp [attachMorGrQuiver]) (embedModMor src tgt deg (H.bdry j)))
      i

theorem attachMorQuiver_bdry_last {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt)) :
    HEq ((attachMorQuiver H src tgt deg z).bdry (Fin.last H.Q.numGen))
        (embedModMor src tgt deg z) := by
  dsimp [attachMorQuiver]
  simp only [Fin.lastCases_last]
  exact cast_heq _ _

theorem attachMorQuiver_bdry_castSucc {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt))
    (j : Fin H.Q.numGen) :
    HEq ((attachMorQuiver H src tgt deg z).bdry j.castSucc)
        (embedModMor src tgt deg (H.bdry j)) := by
  dsimp [attachMorQuiver]
  simp only [Fin.lastCases_castSucc]
  exact cast_heq _ _

theorem projMod_of_heq {R : CommRingData} {Q : GrQuiver} {a₁ a₂ b₁ b₂ : Fin Q.numObj}
    {m₁ m₂ : Int} {u₁ : FreeMod R (Path Q a₁ b₁)} {u₂ : FreeMod R (Path Q a₂ b₂)}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hm : m₁ = m₂) (hu : HEq u₁ u₂)
    (h : projMod m₂ u₂ = u₂) : projMod m₁ u₁ = u₁ := by
  subst ha; subst hb; subst hm; rw [eq_of_heq hu]; exact h

theorem dFree_zero_of_heq {R : CommRingData} {H : FreeDgQuiver R} {a₁ a₂ b₁ b₂ : Fin H.Q.numObj}
    {u₁ : FreeMod R (Path H.Q a₁ b₁)} {u₂ : FreeMod R (Path H.Q a₂ b₂)}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hu : HEq u₁ u₂)
    (h : dFree H u₂ = FreeMod.zero) : dFree H u₁ = FreeMod.zero := by
  subst ha; subst hb; rw [eq_of_heq hu]; exact h

theorem isHomog_of_heq {R : CommRingData} {D : RawDgCat R} {a₁ a₂ b₁ b₂ : D.Obj}
    {m₁ m₂ : Int} {u₁ : D.Hom a₁ b₁} {u₂ : D.Hom a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hm : m₁ = m₂) (hu : HEq u₁ u₂)
    (h : D.IsHomog m₂ u₂) : D.IsHomog m₁ u₁ := by
  subst ha; subst hb; subst hm; rw [eq_of_heq hu]; exact h

theorem eq_of_d_heq {R : CommRingData} {D : RawDgCat R} {a₁ a₂ b₁ b₂ : D.Obj}
    {u₁ : D.Hom a₁ b₁} {u₂ : D.Hom a₂ b₂} {v₁ : D.Hom a₁ b₁} {v₂ : D.Hom a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
    (h : D.d u₂ = v₂) : D.d u₁ = v₁ := by
  subst ha; subst hb; rw [eq_of_heq hu, eq_of_heq hv]; exact h

theorem evalFreeMod_heq_hom {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    {a₁ a₂ b₁ b₂ : Fin Q.numObj}
    {u₁ : FreeMod R (Path Q a₁ b₁)} {u₂ : FreeMod R (Path Q a₂ b₂)}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hu : HEq u₁ u₂) :
    HEq (evalFreeMod hD fobj fgen u₁) (evalFreeMod hD fobj fgen u₂) := by
  subst ha; subst hb; rw [eq_of_heq hu]

theorem dPathList_cons_eq {R : CommRingData} (H : FreeDgQuiver R)
    (x y : Fin H.Q.numObj) (i : Fin H.Q.numGen) (rest : List (Fin H.Q.numGen))
    (hvalid : isValidPath H.Q x y (i :: rest) = true)
    (g : GenSpec H.Q.numObj) (hg : H.Q.gen i = g)
    (ht : g.tgt = y)
    (hrest : isValidPath H.Q x g.src rest = true)
    (b : FreeMod R (Path H.Q g.src g.tgt)) (hb : HEq (H.bdry i) b)
    (hsing : isValidPath H.Q g.src g.tgt [i] = true) :
    dPathList H x y (i :: rest) hvalid =
      ht ▸ FreeMod.add
        (pathComp b (FreeMod.single ⟨rest, hrest⟩ R.one))
        (FreeMod.smul (signPow R g.deg)
          (pathComp (FreeMod.single ⟨[i], hsing⟩ R.one)
            (dPathList H x g.src rest hrest))) := by
  subst hg; subst ht
  rw [← eq_of_heq hb]
  rfl

theorem embedModMor_dPathList {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt))
    (x y : Fin H.Q.numObj) (l : List (Fin H.Q.numGen)) (hvalid : isValidPath H.Q x y l = true) :
    embedModMor src tgt deg (dPathList H x y l hvalid) =
      dPathList (attachMorQuiver H src tgt deg z) x y (l.map Fin.castSucc)
        (isValidPath_liftMor H.Q src tgt deg l hvalid) := by
  induction l generalizing y with
  | nil => rfl
  | cons i rest ih =>
      have htgt : (H.Q.gen i).tgt = y := by
        simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hvalid; exact hvalid.1
      have hrest : isValidPath H.Q x (H.Q.gen i).src rest = true := by
        simp only [isValidPath, Bool.and_eq_true] at hvalid; exact hvalid.2
      subst htgt
      dsimp only [dPathList, List.map_cons]
      rw [embedModMor_add, embedModMor_smul, embedModMor_comp, embedModMor_comp,
          ih (H.Q.gen i).src hrest, embedModMor_single, embedModMor_single]
      symm
      exact dPathList_cons_eq (attachMorQuiver H src tgt deg z) x (H.Q.gen i).tgt
        i.castSucc (rest.map Fin.castSucc) _ (H.Q.gen i)
        (by simp [attachMorGrQuiver]) rfl
        (isValidPath_liftMor H.Q src tgt deg rest hrest)
        (embedModMor src tgt deg (H.bdry i))
        (attachMorQuiver_bdry_castSucc H src tgt deg z i)
        (isValidPath_liftMor H.Q src tgt deg [i] (Path.single H.Q i).property)

theorem embedModMor_dFree {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt))
    {x y : Fin H.Q.numObj} (u : FreeMod R (Path H.Q x y)) :
    embedModMor src tgt deg (dFree H u) =
      dFree (attachMorQuiver H src tgt deg z) (embedModMor src tgt deg u) := by
  apply FreeMod.liftMod_unique
    (FreeMod.freeRMod R (Path (attachMorGrQuiver H.Q src tgt deg) x y))
    (fun u => embedModMor src tgt deg (dFree H u))
    (fun u => dFree (attachMorQuiver H src tgt deg z) (embedModMor src tgt deg u))
  · intro a b; rw [dFree_add, embedModMor_add]
  · intro r a; rw [dFree_smul, embedModMor_smul]
  · intro a b; rw [embedModMor_add, dFree_add]
  · intro r a; rw [embedModMor_smul, dFree_smul]
  · intro p
    rw [dFree_single, embedModMor_single, dFree_single]
    exact embedModMor_dPathList H src tgt deg z x y p.val p.property

theorem isCellQuiver_attachMorQuiver {R : CommRingData} (H : FreeDgQuiver R) (hH : IsCellQuiver H)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt))
    (hz_homog : projMod (deg + 1) z = z) (hz_closed : dFree H z = FreeMod.zero) :
    IsCellQuiver (attachMorQuiver H src tgt deg z) where
  bdry_homog := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · exact projMod_of_heq (m₂ := deg + 1) (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver])
        (by simp [attachMorGrQuiver]) (attachMorQuiver_bdry_last H src tgt deg z)
        (by rw [← embedModMor_proj, hz_homog])
    · intro j
      exact projMod_of_heq (m₂ := (H.Q.gen j).deg + 1) (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver])
        (by simp [attachMorGrQuiver]) (attachMorQuiver_bdry_castSucc H src tgt deg z j)
        (by rw [← embedModMor_proj, hH.bdry_homog j])
  bdry_closed := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · exact dFree_zero_of_heq (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver])
        (attachMorQuiver_bdry_last H src tgt deg z)
        (by rw [← embedModMor_dFree, hz_closed]; rfl)
    · intro j
      exact dFree_zero_of_heq (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver])
        (attachMorQuiver_bdry_castSucc H src tgt deg z j)
        (by rw [← embedModMor_dFree, hH.bdry_closed j]; rfl)

def attachMorInclFunctor {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt)) :
    DgFunctor H.toRawDgCat (attachMorQuiver H src tgt deg z).toRawDgCat :=
  ⟨{ obj := fun x => x, map := embedModMor src tgt deg }, {
    map_add := embedModMor_add src tgt deg
    map_smul := embedModMor_smul src tgt deg
    map_proj := embedModMor_proj src tgt deg
    map_id := fun x => by
      change embedModMor src tgt deg (FreeMod.single (Path.nil H.Q x) R.one) =
        FreeMod.single (Path.nil (attachMorGrQuiver H.Q src tgt deg) x) R.one
      rw [embedModMor_single]; rfl
    map_comp := embedModMor_comp src tgt deg
    map_d := embedModMor_dFree H src tgt deg z
  }⟩

def attachMorNewGen {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt)) :
    (attachMorQuiver H src tgt deg z).toRawDgCat.Hom src tgt :=
  castHom (D := (attachMorQuiver H src tgt deg z).toRawDgCat)
    (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver])
    (FreeMod.single (Path.single (attachMorQuiver H src tgt deg z).Q (Fin.last H.Q.numGen)) R.one)

theorem attachMorNewGen_homog {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt)) :
    (attachMorQuiver H src tgt deg z).toRawDgCat.IsHomog deg (attachMorNewGen H src tgt deg z) := by
  refine isHomog_of_heq (D := (attachMorQuiver H src tgt deg z).toRawDgCat)
    (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver]) rfl
    (castHom_heq (D := (attachMorQuiver H src tgt deg z).toRawDgCat) _ _ _) ?_
  have hdeg : (Path.single (attachMorQuiver H src tgt deg z).Q (Fin.last H.Q.numGen)).deg = deg := by
    rw [Path.deg_single]; simp [attachMorGrQuiver]
  dsimp [RawDgCat.IsHomog, FreeDgQuiver.toRawDgCat]
  have h1 := projMod_single_self (Path.single (attachMorQuiver H src tgt deg z).Q (Fin.last H.Q.numGen)) R.one
  rw [hdeg] at h1
  exact h1

theorem attachMorNewGen_d {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt)) :
    (attachMorQuiver H src tgt deg z).toRawDgCat.d (attachMorNewGen H src tgt deg z) =
      (attachMorInclFunctor H src tgt deg z).val.map z := by
  refine eq_of_d_heq (D := (attachMorQuiver H src tgt deg z).toRawDgCat)
    (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver])
    (castHom_heq (D := (attachMorQuiver H src tgt deg z).toRawDgCat) _ _ _)
    (attachMorQuiver_bdry_last H src tgt deg z).symm ?_
  exact dFree_gen (attachMorQuiver H src tgt deg z) (Fin.last H.Q.numGen)

theorem evalPathList_cons_eq {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R}
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin Q.numGen, D.Hom (fobj (Q.gen i).src) (fobj (Q.gen i).tgt))
    (x y : Fin Q.numObj) (i : Fin Q.numGen) (rest : List (Fin Q.numGen))
    (hvalid : isValidPath Q x y (i :: rest) = true)
    (g : GenSpec Q.numObj) (hg : Q.gen i = g)
    (ht : g.tgt = y)
    (hrest : isValidPath Q x g.src rest = true)
    (fi : D.Hom (fobj g.src) (fobj g.tgt)) (hfi : HEq (fgen i) fi) :
    evalPathList fobj fgen x y (i :: rest) hvalid =
      (congrArg fobj ht) ▸ D.comp fi (evalPathList fobj fgen x g.src rest hrest) := by
  subst hg; subst ht
  rw [← eq_of_heq hfi]
  rfl

theorem evalFreeMod_embedModMor {R : CommRingData} {Q : GrQuiver} {D : RawDgCat R} (hD : IsDgCat D)
    (src tgt : Fin Q.numObj) (deg : Int)
    (fobj : Fin Q.numObj → D.Obj)
    (fgen : ∀ i : Fin (attachMorGrQuiver Q src tgt deg).numGen,
      D.Hom (fobj ((attachMorGrQuiver Q src tgt deg).gen i).src)
            (fobj ((attachMorGrQuiver Q src tgt deg).gen i).tgt))
    (fgen0 : ∀ j : Fin Q.numGen, D.Hom (fobj (Q.gen j).src) (fobj (Q.gen j).tgt))
    (hmatch : ∀ j : Fin Q.numGen, HEq (fgen j.castSucc) (fgen0 j))
    {x y : Fin Q.numObj} (u : FreeMod R (Path Q x y)) :
    evalFreeMod (Q := attachMorGrQuiver Q src tgt deg) hD fobj fgen (embedModMor src tgt deg u) =
      evalFreeMod hD fobj fgen0 u := by
  apply FreeMod.liftMod_unique (FreeMod.dgHomRMod hD (fobj x) (fobj y))
    (fun u => evalFreeMod (Q := attachMorGrQuiver Q src tgt deg) hD fobj fgen (embedModMor src tgt deg u))
    (fun u => evalFreeMod hD fobj fgen0 u)
  · intro a b; rw [embedModMor_add]; exact FreeMod.liftMod_add _ _ _ _
  · intro r a; rw [embedModMor_smul]; exact FreeMod.liftMod_smul _ _ _ _
  · intro a b; exact FreeMod.liftMod_add _ _ _ _
  · intro r a; exact FreeMod.liftMod_smul _ _ _ _
  · intro p
    clear u
    rw [embedModMor_single]
    dsimp [evalFreeMod]
    rw [FreeMod.liftMod_single_one, FreeMod.liftMod_single_one]
    cases p with
    | mk l hp =>
      change evalPathList (Q := attachMorGrQuiver Q src tgt deg) fobj fgen x y (l.map Fin.castSucc) (isValidPath_liftMor Q src tgt deg l hp) =
        evalPathList fobj fgen0 x y l hp
      induction l generalizing y with
      | nil =>
          simp only [isValidPath, decide_eq_true_eq] at hp
          subst hp
          rfl
      | cons i rest ih =>
          have htgt : (Q.gen i).tgt = y := by
            simp only [isValidPath, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
          have hrest : isValidPath Q x (Q.gen i).src rest = true := by
            simp only [isValidPath, Bool.and_eq_true] at hp; exact hp.2
          subst htgt
          change evalPathList (Q := attachMorGrQuiver Q src tgt deg) fobj fgen x (Q.gen i).tgt (i.castSucc :: rest.map Fin.castSucc) _ = _
          rw [evalPathList_cons_eq (Q := attachMorGrQuiver Q src tgt deg) fobj fgen x (Q.gen i).tgt i.castSucc (rest.map Fin.castSucc) _
                (Q.gen i) (by simp [attachMorGrQuiver]) rfl
                (isValidPath_liftMor Q src tgt deg rest hrest) (fgen0 i) (hmatch i)]
          dsimp only [evalPathList]
          rw [ih hrest]

theorem isAttachMorPushout_attachMorQuiver {R : CommRingData} (H : FreeDgQuiver R)
    (src tgt : Fin H.Q.numObj) (deg : Int) (z : FreeMod R (Path H.Q src tgt)) :
    IsAttachMorPushout H.toRawDgCat (attachMorQuiver H src tgt deg z).toRawDgCat
      (attachMorInclFunctor H src tgt deg z) src tgt deg z
      (attachMorNewGen H src tgt deg z)
      (attachMorNewGen_homog H src tgt deg z)
      (attachMorNewGen_d H src tgt deg z) := by
  intro D hD
  let toF : DgFunctor (attachMorQuiver H src tgt deg z).toRawDgCat D →
      AttachMorCone H.toRawDgCat src tgt deg z D :=
    attachMorRestrict (attachMorInclFunctor H src tgt deg z) src tgt deg z
      (attachMorNewGen H src tgt deg z)
      (attachMorNewGen_homog H src tgt deg z)
      (attachMorNewGen_d H src tgt deg z)
  let invF : AttachMorCone H.toRawDgCat src tgt deg z D →
      DgFunctor (attachMorQuiver H src tgt deg z).toRawDgCat D :=
    fun cone =>
      let fobj : Fin H.Q.numObj → D.Obj := cone.base.val.obj
      let fgen : ∀ i : Fin (attachMorQuiver H src tgt deg z).Q.numGen,
          D.Hom (fobj ((attachMorQuiver H src tgt deg z).Q.gen i).src)
                (fobj ((attachMorQuiver H src tgt deg z).Q.gen i).tgt) :=
        fun i =>
          Fin.lastCases
            (motive := fun k => D.Hom (fobj ((attachMorGrQuiver H.Q src tgt deg).gen k).src)
                                      (fobj ((attachMorGrQuiver H.Q src tgt deg).gen k).tgt))
            (castHom (by simp [fobj, attachMorGrQuiver]) (by simp [fobj, attachMorGrQuiver]) cone.img)
            (fun j => castHom (by simp [fobj, attachMorGrQuiver]) (by simp [fobj, attachMorGrQuiver])
              (cone.base.val.map (FreeMod.single (Path.single H.Q j) R.one)))
            i
      have hfgen_last : HEq (fgen (Fin.last H.Q.numGen)) cone.img := by
        dsimp [fgen]; simp only [Fin.lastCases_last]; exact castHom_heq _ _ _
      have hfgen_cast : ∀ j : Fin H.Q.numGen,
          HEq (fgen j.castSucc) (cone.base.val.map (FreeMod.single (Path.single H.Q j) R.one)) := by
        intro j; dsimp [fgen]; simp only [Fin.lastCases_castSucc]; exact castHom_heq _ _ _
      have hfgen_homog : ∀ i, D.IsHomog ((attachMorQuiver H src tgt deg z).Q.gen i).deg (fgen i) := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact isHomog_of_heq (by simp [fobj, attachMorGrQuiver]) (by simp [fobj, attachMorGrQuiver])
            (by simp [attachMorGrQuiver]) hfgen_last cone.img_homog
        · intro j
          refine isHomog_of_heq (m₂ := (H.Q.gen j).deg) (by simp [fobj, attachMorGrQuiver]) (by simp [fobj, attachMorGrQuiver])
            (by simp [attachMorGrQuiver]) (hfgen_cast j) ?_
          dsimp [RawDgCat.IsHomog]
          rw [← cone.base.property.map_proj]
          have hp : H.toRawDgCat.proj (H.Q.gen j).deg (FreeMod.single (Path.single H.Q j) R.one) =
              FreeMod.single (Path.single H.Q j) R.one := by
            dsimp [FreeDgQuiver.toRawDgCat]; rw [← Path.deg_single]; exact projMod_single_self _ _
          rw [hp]
      have hfgen_d : ∀ i, D.d (fgen i) =
          evalFreeMod (Q := attachMorGrQuiver H.Q src tgt deg) hD fobj fgen ((attachMorQuiver H src tgt deg z).bdry i) := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · refine eq_of_d_heq (by simp [fobj, attachMorGrQuiver]) (by simp [fobj, attachMorGrQuiver])
            hfgen_last
            (evalFreeMod_heq_hom (Q := attachMorGrQuiver H.Q src tgt deg) hD fobj fgen (by simp [attachMorGrQuiver])
              (by simp [attachMorGrQuiver]) (attachMorQuiver_bdry_last H src tgt deg z)) ?_
          rw [evalFreeMod_embedModMor hD src tgt deg fobj fgen
                (fun j => cone.base.val.map (FreeMod.single (Path.single H.Q j) R.one))
                hfgen_cast z,
              ← dgFunctor_eq_evalFreeMod H hD cone.base z]
          exact cone.img_d
        · intro j
          refine eq_of_d_heq (by simp [fobj, attachMorGrQuiver]) (by simp [fobj, attachMorGrQuiver])
            (hfgen_cast j)
            (evalFreeMod_heq_hom (Q := attachMorGrQuiver H.Q src tgt deg) hD fobj fgen (by simp [attachMorGrQuiver])
              (by simp [attachMorGrQuiver]) (attachMorQuiver_bdry_castSucc H src tgt deg z j)) ?_
          rw [evalFreeMod_embedModMor hD src tgt deg fobj fgen
                (fun k => cone.base.val.map (FreeMod.single (Path.single H.Q k) R.one))
                hfgen_cast (H.bdry j),
              ← dgFunctor_eq_evalFreeMod H hD cone.base (H.bdry j),
              ← cone.base.property.map_d]
          exact congrArg cone.base.val.map (dFree_gen H j)
      mkQuiverFunctor (attachMorQuiver H src tgt deg z) hD fobj fgen hfgen_homog hfgen_d
  refine ⟨⟨toF, invF, ?_, ?_⟩, fun _ => rfl⟩
  · intro F
    apply quiverFunctor_ext (attachMorQuiver H src tgt deg z) hD
    · rfl
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · dsimp [invF, toF, attachMorRestrict]
        rw [mkQuiverFunctor_gen]
        simp only [Fin.lastCases_last]
        refine (castHom_heq _ _ _).trans ?_
        dsimp [attachMorNewGen]
        have hFheq : ∀ {a₁ a₂ b₁ b₂ : Fin H.Q.numObj}
            {u₁ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₁ b₁}
            {u₂ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₂ b₂},
            a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (F.val.map u₁) (F.val.map u₂) := by
          intro a₁ a₂ b₁ b₂ u₁ u₂ ha hb hu
          subst ha; subst hb; rw [eq_of_heq hu]
        exact hFheq (by simp [attachMorInclFunctor]) (by simp [attachMorInclFunctor])
          (castHom_heq (D := (attachMorQuiver H src tgt deg z).toRawDgCat)
            (by simp [attachMorGrQuiver]) (by simp [attachMorGrQuiver]) _)
      · intro j
        dsimp [invF, toF, attachMorRestrict]
        rw [mkQuiverFunctor_gen]
        simp only [Fin.lastCases_castSucc]
        refine (castHom_heq _ _ _).trans ?_
        dsimp [compDgFunctor, compRawDgFunctor, attachMorInclFunctor]
        rw [embedModMor_single]
        have hFheq : ∀ {a₁ a₂ b₁ b₂ : Fin H.Q.numObj}
            {u₁ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₁ b₁}
            {u₂ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₂ b₂},
            a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (F.val.map u₁) (F.val.map u₂) := by
          intro a₁ a₂ b₁ b₂ u₁ u₂ ha hb hu
          subst ha; subst hb; rw [eq_of_heq hu]
        apply hFheq (by simp) (by simp)
        have hg : (attachMorGrQuiver H.Q src tgt deg).gen j.castSucc = H.Q.gen j := by
          simp [attachMorGrQuiver]
        have hsub : ∀ (g : GenSpec H.Q.numObj)
            (hv : isValidPath (attachMorGrQuiver H.Q src tgt deg) g.src g.tgt [j.castSucc] = true)
            (h1 : g = H.Q.gen j),
            HEq (FreeMod.single (embedPathMor src tgt deg (Path.single H.Q j)) R.one)
                (FreeMod.single (⟨[j.castSucc], hv⟩ : Path (attachMorGrQuiver H.Q src tgt deg) g.src g.tgt) R.one) := by
          intro g hv h1; subst h1; rfl
        exact hsub _ _ hg
  · intro cone
    cases cone with
    | mk base img img_homog img_d =>
      have hbase : compDgFunctor (invF ⟨base, img, img_homog, img_d⟩)
          (attachMorInclFunctor H src tgt deg z) = base := by
        apply quiverFunctor_ext H hD
        · rfl
        · intro j
          dsimp [invF, compDgFunctor, compRawDgFunctor, attachMorInclFunctor]
          rw [embedModMor_single]
          have hFheq : ∀ {a₁ a₂ b₁ b₂ : Fin H.Q.numObj}
              (G : DgFunctor (attachMorQuiver H src tgt deg z).toRawDgCat D)
              {u₁ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₁ b₁}
              {u₂ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₂ b₂},
              a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (G.val.map u₁) (G.val.map u₂) := by
            intro a₁ a₂ b₁ b₂ G u₁ u₂ ha hb hu
            subst ha; subst hb; rw [eq_of_heq hu]
          have hsrc : (H.Q.gen j).src = ((attachMorGrQuiver H.Q src tgt deg).gen j.castSucc).src := by
            simp [attachMorGrQuiver]
          have htgt : (H.Q.gen j).tgt = ((attachMorGrQuiver H.Q src tgt deg).gen j.castSucc).tgt := by
            simp [attachMorGrQuiver]
          refine (hFheq _ (u₂ := FreeMod.single (Path.single (attachMorQuiver H src tgt deg z).Q j.castSucc) R.one) hsrc htgt ?_).trans ?_
          · have hg : (attachMorGrQuiver H.Q src tgt deg).gen j.castSucc = H.Q.gen j := by
              simp [attachMorGrQuiver]
            have hsub : ∀ (g : GenSpec H.Q.numObj)
                (hv : isValidPath (attachMorGrQuiver H.Q src tgt deg) g.src g.tgt [j.castSucc] = true)
                (h1 : g = H.Q.gen j),
                HEq (FreeMod.single (embedPathMor src tgt deg (Path.single H.Q j)) R.one)
                    (FreeMod.single (⟨[j.castSucc], hv⟩ : Path (attachMorGrQuiver H.Q src tgt deg) g.src g.tgt) R.one) := by
              intro g hv h1; subst h1; rfl
            exact hsub _ _ hg
          · rw [mkQuiverFunctor_gen]
            simp only [Fin.lastCases_castSucc]
            exact castHom_heq _ _ _
      have himg : HEq ((invF ⟨base, img, img_homog, img_d⟩).val.map (attachMorNewGen H src tgt deg z))
          img := by
        dsimp [invF, attachMorNewGen]
        have hFheq : ∀ {a₁ a₂ b₁ b₂ : Fin H.Q.numObj}
            (G : DgFunctor (attachMorQuiver H src tgt deg z).toRawDgCat D)
            {u₁ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₁ b₁}
            {u₂ : (attachMorQuiver H src tgt deg z).toRawDgCat.Hom a₂ b₂},
            a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (G.val.map u₁) (G.val.map u₂) := by
          intro a₁ a₂ b₁ b₂ G u₁ u₂ ha hb hu
          subst ha; subst hb; rw [eq_of_heq hu]
        refine (hFheq _ (by simp) (by simp)
          (castHom_heq _ _ _)).trans ?_
        rw [mkQuiverFunctor_gen]
        simp only [Fin.lastCases_last]
        exact castHom_heq _ _ _
      have hcone_ext : ∀ {c₁ c₂ : AttachMorCone H.toRawDgCat src tgt deg z D},
          c₁.base = c₂.base → HEq c₁.img c₂.img → c₁ = c₂ := by
        intro c₁ c₂ hb hi; cases c₁; cases c₂; dsimp at hb hi; subst hb; have h1 := eq_of_heq hi; subst h1; rfl
      exact hcone_ext hbase himg

end ConcretePushouts


/-! ### Section 6: Categorical Pushout Uniqueness & `chain_to_quiver` -/

section PushoutUniqueness

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ ?_ i
      · simp [finList]
      · intro j
        simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
        exact Or.inl ⟨j, ih j, rfl⟩

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      dsimp [finList]
      rw [List.nodup_append]
      refine ⟨List.Pairwise.map Fin.castSucc (fun a b h hab => h (Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) hab))) ih, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_map] at ha
      simp only [List.mem_singleton] at hb
      rcases ha with ⟨j, _, rfl⟩
      subst hb
      exact fun h => Nat.ne_of_lt j.isLt (congrArg (Fin.val : Fin (n + 1) → Nat) h)

theorem filter_finList_succ_length {n : Nat} (p : Fin (n + 1) → Bool) :
    ((finList (n + 1)).filter p).length =
      ((finList n).filter (fun j => p j.castSucc)).length + (if p (Fin.last n) then 1 else 0) := by
  dsimp [finList]
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
  cases h : p (Fin.last n) <;> simp [h] <;> rfl

theorem iso_of_initial {R : CommRingData} {C D : RawDgCat R}
    (hC : IsDgCat C) (hinitC : IsInitialDgCat C)
    (hD : IsDgCat D) (hinitD : IsInitialDgCat D) :
    Nonempty (DgIso C D) := by
  rcases hinitC.2 D hD with ⟨f, hf⟩
  rcases hinitD.2 C hC with ⟨g, hg⟩
  rcases hinitC.2 C hC with ⟨uC, huC⟩
  rcases hinitD.2 D hD with ⟨uD, huD⟩
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := by rw [huC (compDgFunctor g f), ← huC (idDgFunctor C)]
    right_inv := by rw [huD (compDgFunctor f g), ← huD (idDgFunctor D)]
  }⟩

theorem iso_of_attachObjPushout {R : CommRingData} {C₁ C₂ C₁' C₂' : RawDgCat R}
    (e : DgIso C₁ C₂)
    (hC₁' : IsDgCat C₁') (incl₁ : DgFunctor C₁ C₁') (newObj₁ : C₁'.Obj)
    (hpush₁ : IsAttachObjPushout C₁ C₁' incl₁ newObj₁)
    (hC₂' : IsDgCat C₂') (incl₂ : DgFunctor C₂ C₂') (newObj₂ : C₂'.Obj)
    (hpush₂ : IsAttachObjPushout C₂ C₂' incl₂ newObj₂) :
    ∃ iso : DgIso C₁' C₂',
      compDgFunctor iso.toFun incl₁ = compDgFunctor incl₂ e.toFun ∧
      iso.toFun.val.obj newObj₁ = newObj₂ ∧
      compDgFunctor iso.invFun incl₂ = compDgFunctor incl₁ e.invFun ∧
      iso.invFun.val.obj newObj₂ = newObj₁ := by
  rcases hpush₁ C₂' hC₂' with ⟨e₁₂, he₁₂⟩
  rcases hpush₂ C₁' hC₁' with ⟨e₂₁, he₂₁⟩
  rcases hpush₁ C₁' hC₁' with ⟨e₁₁, he₁₁⟩
  rcases hpush₂ C₂' hC₂' with ⟨e₂₂, he₂₂⟩
  let f : DgFunctor C₁' C₂' := e₁₂.invFun (compDgFunctor incl₂ e.toFun, newObj₂)
  let g : DgFunctor C₂' C₁' := e₂₁.invFun (compDgFunctor incl₁ e.invFun, newObj₁)
  have hf_eq : (compDgFunctor f incl₁, f.val.obj newObj₁) =
      (compDgFunctor incl₂ e.toFun, newObj₂) := by
    rw [← he₁₂ f]; exact e₁₂.right_inv _
  have hg_eq : (compDgFunctor g incl₂, g.val.obj newObj₂) =
      (compDgFunctor incl₁ e.invFun, newObj₁) := by
    rw [← he₂₁ g]; exact e₂₁.right_inv _
  have hf_incl : compDgFunctor f incl₁ = compDgFunctor incl₂ e.toFun := congrArg Prod.fst hf_eq
  have hf_obj : f.val.obj newObj₁ = newObj₂ := congrArg Prod.snd hf_eq
  have hg_incl : compDgFunctor g incl₂ = compDgFunctor incl₁ e.invFun := congrArg Prod.fst hg_eq
  have hg_obj : g.val.obj newObj₂ = newObj₁ := congrArg Prod.snd hg_eq
  have hleft : compDgFunctor g f = idDgFunctor C₁' := by
    apply e₁₁.injective
    change e₁₁.toFun _ = e₁₁.toFun _
    rw [he₁₁, he₁₁]
    apply Prod.ext
    · rw [compDgFunctor_assoc, hf_incl, ← compDgFunctor_assoc, hg_incl,
          compDgFunctor_assoc, e.left_inv, compDgFunctor_id_right, compDgFunctor_id_left]
    · dsimp [compDgFunctor, compRawDgFunctor, idDgFunctor, idRawDgFunctor]
      rw [hf_obj, hg_obj]
  have hright : compDgFunctor f g = idDgFunctor C₂' := by
    apply e₂₂.injective
    change e₂₂.toFun _ = e₂₂.toFun _
    rw [he₂₂, he₂₂]
    apply Prod.ext
    · rw [compDgFunctor_assoc, hg_incl, ← compDgFunctor_assoc, hf_incl,
          compDgFunctor_assoc, e.right_inv, compDgFunctor_id_right, compDgFunctor_id_left]
    · dsimp [compDgFunctor, compRawDgFunctor, idDgFunctor, idRawDgFunctor]
      rw [hg_obj, hf_obj]
  exact ⟨⟨f, g, hleft, hright⟩, hf_incl, hf_obj, hg_incl, hg_obj⟩

theorem attachMorCone_ext_gen {R : CommRingData} {C D : RawDgCat R}
    {src tgt : C.Obj} {deg : Int} {z : C.Hom src tgt}
    {c₁ c₂ : AttachMorCone C src tgt deg z D}
    (hbase : c₁.base = c₂.base) (himg : HEq c₁.img c₂.img) : c₁ = c₂ := by
  cases c₁; cases c₂; dsimp at hbase himg; subst hbase; have h := eq_of_heq himg; subst h; rfl

theorem iso_of_attachMorPushout {R : CommRingData} {C₁ C₂ C₁' C₂' : RawDgCat R}
    (e : DgIso C₁ C₂)
    (hC₁' : IsDgCat C₁') (incl₁ : DgFunctor C₁ C₁')
    (src tgt : C₁.Obj) (deg : Int) (z : C₁.Hom src tgt)
    (newMor₁ : C₁'.Hom (incl₁.val.obj src) (incl₁.val.obj tgt))
    (hnew₁_homog : C₁'.IsHomog deg newMor₁) (hnew₁_d : C₁'.d newMor₁ = incl₁.val.map z)
    (hpush₁ : IsAttachMorPushout C₁ C₁' incl₁ src tgt deg z newMor₁ hnew₁_homog hnew₁_d)
    (hC₂' : IsDgCat C₂') (incl₂ : DgFunctor C₂ C₂')
    (newMor₂ : C₂'.Hom (incl₂.val.obj (e.toFun.val.obj src)) (incl₂.val.obj (e.toFun.val.obj tgt)))
    (hnew₂_homog : C₂'.IsHomog deg newMor₂)
    (hnew₂_d : C₂'.d newMor₂ = incl₂.val.map (e.toFun.val.map z))
    (hpush₂ : IsAttachMorPushout C₂ C₂' incl₂
      (e.toFun.val.obj src) (e.toFun.val.obj tgt) deg (e.toFun.val.map z)
      newMor₂ hnew₂_homog hnew₂_d) :
    ∃ iso : DgIso C₁' C₂',
      compDgFunctor iso.toFun incl₁ = compDgFunctor incl₂ e.toFun ∧
      compDgFunctor iso.invFun incl₂ = compDgFunctor incl₁ e.invFun := by
  rcases hpush₁ C₂' hC₂' with ⟨e₁₂, he₁₂⟩
  rcases hpush₂ C₁' hC₁' with ⟨e₂₁, he₂₁⟩
  rcases hpush₁ C₁' hC₁' with ⟨e₁₁, he₁₁⟩
  rcases hpush₂ C₂' hC₂' with ⟨e₂₂, he₂₂⟩
  let cone₁₂ : AttachMorCone C₁ src tgt deg z C₂' := {
    base := compDgFunctor incl₂ e.toFun
    img := newMor₂
    img_homog := hnew₂_homog
    img_d := hnew₂_d
  }
  have hobj_l : ∀ x : C₁.Obj, e.invFun.val.obj (e.toFun.val.obj x) = x := fun x =>
    congrArg (fun F => F.val.obj x) e.left_inv
  have hmap_l : ∀ {x y : C₁.Obj} (u : C₁.Hom x y),
      HEq (e.invFun.val.map (e.toFun.val.map u)) u := by
    intro x y u
    have h1 := e.left_inv
    change HEq ((compDgFunctor e.invFun e.toFun).val.map u) ((idDgFunctor C₁).val.map u)
    rw [h1]
  let newMor₁_cast : C₁'.Hom (incl₁.val.obj (e.invFun.val.obj (e.toFun.val.obj src)))
      (incl₁.val.obj (e.invFun.val.obj (e.toFun.val.obj tgt))) :=
    castHom (D := C₁') (congrArg incl₁.val.obj (hobj_l src).symm)
      (congrArg incl₁.val.obj (hobj_l tgt).symm) newMor₁
  let cone₂₁ : AttachMorCone C₂ (e.toFun.val.obj src) (e.toFun.val.obj tgt) deg
      (e.toFun.val.map z) C₁' := {
    base := compDgFunctor incl₁ e.invFun
    img := newMor₁_cast
    img_homog := by
      dsimp [newMor₁_cast, RawDgCat.IsHomog, compDgFunctor, compRawDgFunctor]
      rw [castHom_proj (D := C₁')]
      congr 1
    img_d := by
      dsimp [newMor₁_cast, compDgFunctor, compRawDgFunctor]
      rw [castHom_d, hnew₁_d]
      apply eq_of_heq
      refine (castHom_heq _ _ _).trans ?_
      have hFheq : ∀ {a₁ a₂ b₁ b₂ : C₁.Obj} {u₁ : C₁.Hom a₁ b₁} {u₂ : C₁.Hom a₂ b₂},
          a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (incl₁.val.map u₁) (incl₁.val.map u₂) := by
        intro a₁ a₂ b₁ b₂ u₁ u₂ ha hb hu; subst ha; subst hb; rw [eq_of_heq hu]
      exact (hFheq (hobj_l src) (hobj_l tgt) (hmap_l z)).symm
  }
  let f : DgFunctor C₁' C₂' := e₁₂.invFun cone₁₂
  let g : DgFunctor C₂' C₁' := e₂₁.invFun cone₂₁
  have hf_cone : attachMorRestrict incl₁ src tgt deg z newMor₁ hnew₁_homog hnew₁_d f = cone₁₂ := by
    rw [← he₁₂ f]; exact e₁₂.right_inv cone₁₂
  have hg_cone : attachMorRestrict incl₂ (e.toFun.val.obj src) (e.toFun.val.obj tgt) deg
      (e.toFun.val.map z) newMor₂ hnew₂_homog hnew₂_d g = cone₂₁ := by
    rw [← he₂₁ g]; exact e₂₁.right_inv cone₂₁
  have hf_incl : compDgFunctor f incl₁ = compDgFunctor incl₂ e.toFun :=
    congrArg AttachMorCone.base hf_cone
  have hg_incl : compDgFunctor g incl₂ = compDgFunctor incl₁ e.invFun :=
    congrArg AttachMorCone.base hg_cone
  have hcone_img : ∀ {C D : RawDgCat R} {s t : C.Obj} {d : Int} {z0 : C.Hom s t}
      {c₁ c₂ : AttachMorCone C s t d z0 D}, c₁ = c₂ → HEq c₁.img c₂.img := by
    intro _ _ _ _ _ _ c₁ c₂ h; subst h; rfl
  have hf_mor : HEq (f.val.map newMor₁) newMor₂ := hcone_img hf_cone
  have hg_mor : HEq (g.val.map newMor₂) newMor₁ :=
    (hcone_img hg_cone).trans (castHom_heq _ _ _)
  have hleft : compDgFunctor g f = idDgFunctor C₁' := by
    apply e₁₁.injective
    change e₁₁.toFun _ = e₁₁.toFun _
    rw [he₁₁, he₁₁]
    apply attachMorCone_ext_gen
    · dsimp [attachMorRestrict]
      rw [compDgFunctor_assoc, hf_incl, ← compDgFunctor_assoc, hg_incl,
          compDgFunctor_assoc, e.left_inv, compDgFunctor_id_right, compDgFunctor_id_left]
    · dsimp [attachMorRestrict, compDgFunctor, compRawDgFunctor, idDgFunctor, idRawDgFunctor]
      have hGheq : ∀ {a₁ a₂ b₁ b₂ : C₂'.Obj} {u₁ : C₂'.Hom a₁ b₁} {u₂ : C₂'.Hom a₂ b₂},
          a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (g.val.map u₁) (g.val.map u₂) := by
        intro a₁ a₂ b₁ b₂ u₁ u₂ ha hb hu; subst ha; subst hb; rw [eq_of_heq hu]
      have ha : f.val.obj (incl₁.val.obj src) = incl₂.val.obj (e.toFun.val.obj src) :=
        congrArg (fun F => F.val.obj src) hf_incl
      have hb : f.val.obj (incl₁.val.obj tgt) = incl₂.val.obj (e.toFun.val.obj tgt) :=
        congrArg (fun F => F.val.obj tgt) hf_incl
      exact (hGheq ha hb hf_mor).trans hg_mor
  have hright : compDgFunctor f g = idDgFunctor C₂' := by
    apply e₂₂.injective
    change e₂₂.toFun _ = e₂₂.toFun _
    rw [he₂₂, he₂₂]
    apply attachMorCone_ext_gen
    · dsimp [attachMorRestrict]
      rw [compDgFunctor_assoc, hg_incl, ← compDgFunctor_assoc, hf_incl,
          compDgFunctor_assoc, e.right_inv, compDgFunctor_id_right, compDgFunctor_id_left]
    · dsimp [attachMorRestrict, compDgFunctor, compRawDgFunctor, idDgFunctor, idRawDgFunctor]
      have hFheq : ∀ {a₁ a₂ b₁ b₂ : C₁'.Obj} {u₁ : C₁'.Hom a₁ b₁} {u₂ : C₁'.Hom a₂ b₂},
          a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (f.val.map u₁) (f.val.map u₂) := by
        intro a₁ a₂ b₁ b₂ u₁ u₂ ha hb hu; subst ha; subst hb; rw [eq_of_heq hu]
      have ha : g.val.obj (incl₂.val.obj (e.toFun.val.obj src)) = incl₁.val.obj src := by
        have h1 := congrArg (fun F => F.val.obj (e.toFun.val.obj src)) hg_incl
        dsimp [compDgFunctor, compRawDgFunctor] at h1
        rw [hobj_l src] at h1
        exact h1
      have hb : g.val.obj (incl₂.val.obj (e.toFun.val.obj tgt)) = incl₁.val.obj tgt := by
        have h1 := congrArg (fun F => F.val.obj (e.toFun.val.obj tgt)) hg_incl
        dsimp [compDgFunctor, compRawDgFunctor] at h1
        rw [hobj_l tgt] at h1
        exact h1
      exact (hFheq ha hb hg_mor).trans hf_mor
  exact ⟨⟨f, g, hleft, hright⟩, hf_incl, hg_incl⟩

theorem chain_to_quiver {R : CommRingData} {H : RawDgCat R} (chain : FiniteICellChain H) :
    IsDgCat H ∧
    ∃ (QH : FreeDgQuiver R), IsCellQuiver QH ∧
      ∃ (iso : DgIso H QH.toRawDgCat),
        QH.Q.numObj = chain.objCount ∧
        ∀ (inG : H.Obj → Bool),
          ((finList QH.Q.numObj).filter (fun i => inG (iso.invFun.val.obj i))).length =
            chain.countSelected inG := by
  induction chain with
  | empty C hcat hinit =>
      refine ⟨hcat, emptyQuiver R, isCellQuiver_emptyQuiver R, ?_⟩
      rcases iso_of_initial hcat hinit
        (isDgCat_freeDgQuiver (emptyQuiver R) (isCellQuiver_emptyQuiver R))
        (isInitialDgCat_emptyQuiver R) with ⟨iso⟩
      exact ⟨iso, rfl, fun _ => rfl⟩
  | attachObj chain hcat' incl newObj hpush ih =>
      rcases ih with ⟨_, QH, hQH, iso, hnum, hcnt⟩
      let QH' := attachObjQuiver QH
      have hQH' : IsCellQuiver QH' := isCellQuiver_attachObjQuiver QH hQH
      have hcatQH' : IsDgCat QH'.toRawDgCat := isDgCat_freeDgQuiver QH' hQH'
      rcases iso_of_attachObjPushout iso hcat' incl newObj hpush
        hcatQH' (attachObjInclFunctor QH) (Fin.last QH.Q.numObj)
        (isAttachObjPushout_attachObjQuiver QH) with ⟨iso', _, _, hinv_incl, hinv_obj⟩
      refine ⟨hcat', QH', hQH', iso', by simp [QH', FiniteICellChain.objCount, hnum], fun inG => ?_⟩
      dsimp [QH', FiniteICellChain.countSelected]
      rw [filter_finList_succ_length, hinv_obj]
      have hfun : (fun j : Fin QH.Q.numObj => inG (iso'.invFun.val.obj j.castSucc)) =
          (fun j => inG (incl.val.obj (iso.invFun.val.obj j))) := by
        funext j
        have h1 := congrArg (fun F => F.val.obj j) hinv_incl
        dsimp [compDgFunctor, compRawDgFunctor, attachObjInclFunctor] at h1
        rw [h1]
      rw [hfun, hcnt (fun x => inG (incl.val.obj x))]
  | attachMor chain hcat' incl src tgt deg z hz_homog hz_closed newMor hnew_homog hnew_d hpush ih =>
      rcases ih with ⟨hcatC, QH, hQH, iso, hnum, hcnt⟩
      have hcatQH : IsDgCat QH.toRawDgCat := isDgCat_freeDgQuiver QH hQH
      let src' := iso.toFun.val.obj src
      let tgt' := iso.toFun.val.obj tgt
      let z' := iso.toFun.val.map z
      have hz'_homog : projMod (deg + 1) z' = z' := by
        change QH.toRawDgCat.proj (deg + 1) (iso.toFun.val.map z) = iso.toFun.val.map z
        rw [← iso.toFun.property.map_proj, hz_homog]
      have hz'_closed : dFree QH z' = FreeMod.zero := by
        change QH.toRawDgCat.d (iso.toFun.val.map z) = QH.toRawDgCat.zero src' tgt'
        rw [← iso.toFun.property.map_d, hz_closed, dg_functor_map_zero hcatC hcatQH]
      let QH' := attachMorQuiver QH src' tgt' deg z'
      have hQH' : IsCellQuiver QH' := isCellQuiver_attachMorQuiver QH hQH src' tgt' deg z' hz'_homog hz'_closed
      have hcatQH' : IsDgCat QH'.toRawDgCat := isDgCat_freeDgQuiver QH' hQH'
      rcases iso_of_attachMorPushout iso hcat' incl src tgt deg z newMor hnew_homog hnew_d hpush
        hcatQH' (attachMorInclFunctor QH src' tgt' deg z')
        (attachMorNewGen QH src' tgt' deg z')
        (attachMorNewGen_homog QH src' tgt' deg z')
        (attachMorNewGen_d QH src' tgt' deg z')
        (isAttachMorPushout_attachMorQuiver QH src' tgt' deg z') with ⟨iso', _, hinv_incl⟩
      refine ⟨hcat', QH', hQH', iso', by simp [QH', FiniteICellChain.objCount, hnum], fun inG => ?_⟩
      dsimp [QH', FiniteICellChain.countSelected]
      have hfun : (fun j : Fin QH.Q.numObj => inG (iso'.invFun.val.obj j)) =
          (fun j => inG (incl.val.obj (iso.invFun.val.obj j))) := by
        funext j
        have h1 := congrArg (fun F => F.val.obj j) hinv_incl
        dsimp [compDgFunctor, compRawDgFunctor, attachMorInclFunctor] at h1
        rw [h1]
      rw [hfun, hcnt (fun x => inG (incl.val.obj x))]

end PushoutUniqueness


/-! ### Section 7: Iterative Drinfeld Attachment & Contractibility (Part 1) -/

section DrinfeldConstruction

def decEqObjOfIso {R : CommRingData} {H : RawDgCat R} {QH : FreeDgQuiver R}
    (iso : DgIso H QH.toRawDgCat) : DecidableEq H.Obj :=
  fun a b =>
    if h : iso.toFun.val.obj a = iso.toFun.val.obj b then
      isTrue (by
        have h1 := congrArg iso.invFun.val.obj h
        have hl : ∀ x, iso.invFun.val.obj (iso.toFun.val.obj x) = x := fun x =>
          congrArg (fun F => F.val.obj x) iso.left_inv
        rw [hl a, hl b] at h1
        exact h1)
    else
      isFalse (fun hab => h (congrArg iso.toFun.val.obj hab))

theorem attachMor_of_iso {R : CommRingData} {H : RawDgCat R}
    (hH : IsDgCat H) (chain : FiniteICellChain H)
    (QH : FreeDgQuiver R) (hQH : IsCellQuiver QH) (iso : DgIso H QH.toRawDgCat)
    (src tgt : H.Obj) (deg : Int) (z : H.Hom src tgt)
    (hz_homog : H.IsHomog (deg + 1) z) (hz_closed : H.d z = H.zero src tgt) :
    let src' := iso.toFun.val.obj src
    let tgt' := iso.toFun.val.obj tgt
    let z' := iso.toFun.val.map z
    let QH' := attachMorQuiver QH src' tgt' deg z'
    let Q' := QH'.toRawDgCat
    let incl : DgFunctor H Q' := compDgFunctor (attachMorInclFunctor QH src' tgt' deg z') iso.toFun
    let newMor : Q'.Hom (incl.val.obj src) (incl.val.obj tgt) := attachMorNewGen QH src' tgt' deg z'
    IsCellQuiver QH' ∧
    IsDgCat Q' ∧
    ∃ (hnew_homog : Q'.IsHomog deg newMor)
      (hnew_d : Q'.d newMor = incl.val.map z)
      (_hpush : IsAttachMorPushout H Q' incl src tgt deg z newMor hnew_homog hnew_d),
      ∃ chain' : FiniteICellChain Q',
        chain'.objCount = chain.objCount ∧
        chain'.cellCount = chain.cellCount + 1 := by
  intro src' tgt' z' QH' Q' incl newMor
  have hcatQH : IsDgCat QH.toRawDgCat := isDgCat_freeDgQuiver QH hQH
  have hz'_homog : projMod (deg + 1) z' = z' := by
    change QH.toRawDgCat.proj (deg + 1) (iso.toFun.val.map z) = iso.toFun.val.map z
    rw [← iso.toFun.property.map_proj, hz_homog]
  have hz'_closed : dFree QH z' = FreeMod.zero := by
    change QH.toRawDgCat.d (iso.toFun.val.map z) = QH.toRawDgCat.zero src' tgt'
    rw [← iso.toFun.property.map_d, hz_closed, dg_functor_map_zero hH hcatQH]
  have hQH' : IsCellQuiver QH' :=
    isCellQuiver_attachMorQuiver QH hQH src' tgt' deg z' hz'_homog hz'_closed
  have hQ' : IsDgCat Q' := isDgCat_freeDgQuiver QH' hQH'
  have hnew_homog : Q'.IsHomog deg newMor := attachMorNewGen_homog QH src' tgt' deg z'
  have hnew_d : Q'.d newMor = incl.val.map z := attachMorNewGen_d QH src' tgt' deg z'
  have hpush : IsAttachMorPushout H Q' incl src tgt deg z newMor hnew_homog hnew_d := by
    intro D hD
    rcases isAttachMorPushout_attachMorQuiver QH src' tgt' deg z' D hD with ⟨eQ, heQ⟩
    let toCone : AttachMorCone QH.toRawDgCat src' tgt' deg z' D → AttachMorCone H src tgt deg z D :=
      fun c => {
        base := compDgFunctor c.base iso.toFun
        img := c.img
        img_homog := c.img_homog
        img_d := c.img_d
      }
    have hobj_r : ∀ x : QH.toRawDgCat.Obj, iso.toFun.val.obj (iso.invFun.val.obj x) = x := fun x =>
      congrArg (fun F => F.val.obj x) iso.right_inv
    have hobj_l : ∀ x : H.Obj, iso.invFun.val.obj (iso.toFun.val.obj x) = x := fun x =>
      congrArg (fun F => F.val.obj x) iso.left_inv
    have hmap_l : ∀ {x y : H.Obj} (u : H.Hom x y),
        HEq (iso.invFun.val.map (iso.toFun.val.map u)) u := by
      intro x y u
      change HEq ((compDgFunctor iso.invFun iso.toFun).val.map u) ((idDgFunctor H).val.map u)
      rw [iso.left_inv]
    let invCone : AttachMorCone H src tgt deg z D → AttachMorCone QH.toRawDgCat src' tgt' deg z' D :=
      fun c => {
        base := compDgFunctor c.base iso.invFun
        img := castHom (D := D)
          (congrArg c.base.val.obj (hobj_l src).symm)
          (congrArg c.base.val.obj (hobj_l tgt).symm)
          c.img
        img_homog := by
          dsimp [RawDgCat.IsHomog, compDgFunctor, compRawDgFunctor]
          rw [castHom_proj (D := D)]
          congr 1
          exact c.img_homog
        img_d := by
          dsimp [compDgFunctor, compRawDgFunctor]
          rw [castHom_d (D := D), c.img_d]
          apply eq_of_heq
          refine (castHom_heq _ _ _).trans ?_
          have hFheq : ∀ {a₁ a₂ b₁ b₂ : H.Obj} {u₁ : H.Hom a₁ b₁} {u₂ : H.Hom a₂ b₂},
              a₁ = a₂ → b₁ = b₂ → HEq u₁ u₂ → HEq (c.base.val.map u₁) (c.base.val.map u₂) := by
            intro a₁ a₂ b₁ b₂ u₁ u₂ ha hb hu; subst ha; subst hb; rw [eq_of_heq hu]
          exact (hFheq (hobj_l src) (hobj_l tgt) (hmap_l z)).symm
      }
    let eCone : Equiv (AttachMorCone QH.toRawDgCat src' tgt' deg z' D) (AttachMorCone H src tgt deg z D) := {
      toFun := toCone
      invFun := invCone
      left_inv := fun c => by
        apply attachMorCone_ext_gen
        · dsimp [invCone, toCone]
          rw [compDgFunctor_assoc, iso.right_inv, compDgFunctor_id_right]
        · dsimp [invCone, toCone]
          exact castHom_heq _ _ _
      right_inv := fun c => by
        apply attachMorCone_ext_gen
        · dsimp [invCone, toCone]
          rw [compDgFunctor_assoc, iso.left_inv, compDgFunctor_id_right]
        · dsimp [invCone, toCone]
          exact castHom_heq _ _ _
    }
    refine ⟨eQ.trans eCone, fun F => ?_⟩
    change eCone.toFun (eQ.toFun F) = _
    rw [heQ F]
    rfl
  exact ⟨hQH', hQ', hnew_homog, hnew_d, hpush,
    FiniteICellChain.attachMor chain hQ' incl src tgt deg z hz_homog hz_closed
      newMor hnew_homog hnew_d hpush,
    rfl, rfl⟩

structure PartialDrinfeldCone {R : CommRingData} (H : RawDgCat R)
    (xs : List H.Obj) (D : RawDgCat R) where
  base : DgFunctor H D
  contract : ∀ (x : H.Obj), x ∈ xs → D.Hom (base.val.obj x) (base.val.obj x)
  contract_homog : ∀ (x : H.Obj) (hx : x ∈ xs), D.IsHomog (-1) (contract x hx)
  contract_d : ∀ (x : H.Obj) (hx : x ∈ xs), D.d (contract x hx) = D.id (base.val.obj x)

def partialDrinfeldRestrict {R : CommRingData} {H Q D : RawDgCat R}
    (incl : DgFunctor H Q) (xs : List H.Obj)
    (eps : ∀ (x : H.Obj), x ∈ xs → Q.Hom (incl.val.obj x) (incl.val.obj x))
    (heps_homog : ∀ x hx, Q.IsHomog (-1) (eps x hx))
    (heps_d : ∀ x hx, Q.d (eps x hx) = Q.id (incl.val.obj x))
    (F : DgFunctor Q D) : PartialDrinfeldCone H xs D where
  base := compDgFunctor F incl
  contract := fun x hx => F.val.map (eps x hx)
  contract_homog := fun x hx => by
    dsimp [RawDgCat.IsHomog, compDgFunctor, compRawDgFunctor]
    rw [← F.property.map_proj, heps_homog x hx]
  contract_d := fun x hx => by
    dsimp [compDgFunctor, compRawDgFunctor]
    rw [← F.property.map_d, heps_d x hx, F.property.map_id]

theorem partialDrinfeldCone_ext {R : CommRingData} {H D : RawDgCat R} {xs : List H.Obj}
    {c₁ c₂ : PartialDrinfeldCone H xs D}
    (hbase : c₁.base = c₂.base)
    (hcon : ∀ x (hx : x ∈ xs), HEq (c₁.contract x hx) (c₂.contract x hx)) :
    c₁ = c₂ := by
  cases c₁ with
  | mk b₁ k₁ kh₁ kd₁ =>
    cases c₂ with
    | mk b₂ k₂ kh₂ kd₂ =>
      dsimp at hbase hcon
      subst hbase
      have hk : k₁ = k₂ := by
        funext x hx
        exact eq_of_heq (hcon x hx)
      subst hk
      rfl

theorem attachDrinfeldList {R : CommRingData} {H : RawDgCat R}
    (hH : IsDgCat H) (chain : FiniteICellChain H)
    (QH : FreeDgQuiver R) (hQH : IsCellQuiver QH) (iso : DgIso H QH.toRawDgCat)
    (xs : List H.Obj) (hnd : xs.Nodup) :
    ∃ (Q : RawDgCat R) (incl : DgFunctor H Q)
      (eps : ∀ (x : H.Obj), x ∈ xs → Q.Hom (incl.val.obj x) (incl.val.obj x)),
      IsDgCat Q ∧
      (∃ (QQ : FreeDgQuiver R), IsCellQuiver QQ ∧ Nonempty (DgIso Q QQ.toRawDgCat)) ∧
      (∃ chainQ : FiniteICellChain Q,
        chainQ.objCount = chain.objCount ∧
        chainQ.cellCount = chain.cellCount + xs.length) ∧
      ∃ (heps_homog : ∀ x hx, Q.IsHomog (-1) (eps x hx))
        (heps_d : ∀ x hx, Q.d (eps x hx) = Q.id (incl.val.obj x)),
        ∀ (D : RawDgCat R), IsDgCat D →
          ∃ e : Equiv (DgFunctor Q D) (PartialDrinfeldCone H xs D),
            ∀ F, e.toFun F = partialDrinfeldRestrict incl xs eps heps_homog heps_d F := by
  have : DecidableEq H.Obj := decEqObjOfIso iso
  induction xs with
  | nil =>
      refine ⟨H, idDgFunctor H, (fun _ hx => nomatch hx), hH, ⟨QH, hQH, ⟨iso⟩⟩,
        ⟨chain, rfl, rfl⟩, (fun _ hx => nomatch hx), (fun _ hx => nomatch hx), fun D _ => ?_⟩
      refine ⟨{
        toFun := partialDrinfeldRestrict (idDgFunctor H) []
          (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
        invFun := fun c => c.base
        left_inv := fun F => compDgFunctor_id_right F
        right_inv := fun c => by
          apply partialDrinfeldCone_ext
          · exact compDgFunctor_id_right c.base
          · intro _ hx; exact nomatch hx
      }, fun _ => rfl⟩
  | cons x rest ih =>
      have hnd_pair := List.nodup_cons.mp hnd
      have hx_not_mem : x ∉ rest := hnd_pair.1
      have hnd_rest : rest.Nodup := hnd_pair.2
      rcases ih hnd_rest with
        ⟨Q₁, incl₁, eps₁, hQ₁, ⟨QQ₁, hQQ₁, ⟨iso₁⟩⟩, ⟨chain₁, hobj₁, hcell₁⟩,
         heps₁_homog, heps₁_d, hUP₁⟩
      have hid_homog : Q₁.IsHomog (-1 + 1) (Q₁.id (incl₁.val.obj x)) := by
        exact hQ₁.id_homog (incl₁.val.obj x)
      have hid_closed : Q₁.d (Q₁.id (incl₁.val.obj x)) = Q₁.zero (incl₁.val.obj x) (incl₁.val.obj x) :=
        dg_d_id hQ₁ (incl₁.val.obj x)
      rcases attachMor_of_iso hQ₁ chain₁ QQ₁ hQQ₁ iso₁
        (incl₁.val.obj x) (incl₁.val.obj x) (-1) (Q₁.id (incl₁.val.obj x))
        hid_homog hid_closed with
        ⟨hQQ₂, hQ₂, hnew_homog, hnew_d, hpush, ⟨chain₂, hobj₂, hcell₂⟩⟩
      let src' := iso₁.toFun.val.obj (incl₁.val.obj x)
      let z' := iso₁.toFun.val.map (Q₁.id (incl₁.val.obj x))
      let QQ₂ := attachMorQuiver QQ₁ src' src' (-1) z'
      let Q₂ := QQ₂.toRawDgCat
      let stepIncl : DgFunctor Q₁ Q₂ := compDgFunctor (attachMorInclFunctor QQ₁ src' src' (-1) z') iso₁.toFun
      let h_new : Q₂.Hom (stepIncl.val.obj (incl₁.val.obj x)) (stepIncl.val.obj (incl₁.val.obj x)) :=
        attachMorNewGen QQ₁ src' src' (-1) z'
      let incl₂ : DgFunctor H Q₂ := compDgFunctor stepIncl incl₁
      have hnew_d' : Q₂.d h_new = Q₂.id (incl₂.val.obj x) := by
        rw [hnew_d, stepIncl.property.map_id]; rfl
      let eps₂ : ∀ (y : H.Obj), y ∈ x :: rest → Q₂.Hom (incl₂.val.obj y) (incl₂.val.obj y) :=
        fun y hy =>
          if hyx : y = x then
            castHom (D := Q₂) (congrArg incl₂.val.obj hyx.symm) (congrArg incl₂.val.obj hyx.symm) h_new
          else
            stepIncl.val.map (eps₁ y ((List.mem_cons.mp hy).resolve_left hyx))
      have heps₂_homog : ∀ y hy, Q₂.IsHomog (-1) (eps₂ y hy) := by
        intro y hy
        dsimp [eps₂]
        by_cases hyx : y = x
        · simp only [hyx, ↓reduceDIte]
          subst hyx
          exact hnew_homog
        · simp only [hyx, ↓reduceDIte]
          dsimp [RawDgCat.IsHomog, incl₂, compDgFunctor, compRawDgFunctor]
          rw [← stepIncl.property.map_proj, heps₁_homog]
      have heps₂_d : ∀ y hy, Q₂.d (eps₂ y hy) = Q₂.id (incl₂.val.obj y) := by
        intro y hy
        dsimp [eps₂]
        by_cases hyx : y = x
        · simp only [hyx, ↓reduceDIte]
          subst hyx
          exact hnew_d'
        · simp only [hyx, ↓reduceDIte]
          dsimp [incl₂, compDgFunctor, compRawDgFunctor]
          rw [← stepIncl.property.map_d, heps₁_d, stepIncl.property.map_id]
      refine ⟨Q₂, incl₂, eps₂, hQ₂, ⟨QQ₂, hQQ₂, ⟨DgIso.refl Q₂⟩⟩,
        ⟨chain₂, by rw [hobj₂, hobj₁], by rw [hcell₂, hcell₁]; simp [Nat.add_assoc]⟩,
        heps₂_homog, heps₂_d, fun D hD => ?_⟩
      rcases hpush D hD with ⟨eStep, heStep⟩
      rcases hUP₁ D hD with ⟨eRest, heRest⟩
      let toBig : AttachMorCone Q₁ (incl₁.val.obj x) (incl₁.val.obj x) (-1)
          (Q₁.id (incl₁.val.obj x)) D → PartialDrinfeldCone H (x :: rest) D :=
        fun cone =>
          let cRest := eRest.toFun cone.base
          {
            base := cRest.base
            contract := fun y hy =>
              if hyx : y = x then
                have hbase_eq : cRest.base = compDgFunctor cone.base incl₁ :=
                  congrArg PartialDrinfeldCone.base (heRest cone.base)
                castHom (D := D)
                  (by rw [hbase_eq, hyx]; rfl)
                  (by rw [hbase_eq, hyx]; rfl)
                  cone.img
              else
                cRest.contract y ((List.mem_cons.mp hy).resolve_left hyx)
            contract_homog := fun y hy => by
              dsimp
              by_cases hyx : y = x
              · simp only [hyx, ↓reduceDIte]
                dsimp [RawDgCat.IsHomog]
                rw [castHom_proj (D := D)]
                congr 1
                exact cone.img_homog
              · simp only [hyx, ↓reduceDIte]
                exact cRest.contract_homog y _
            contract_d := fun y hy => by
              dsimp
              by_cases hyx : y = x
              · simp only [hyx, ↓reduceDIte]
                rw [castHom_d (D := D), cone.img_d, cone.base.property.map_id]
                exact castHom_id _
              · simp only [hyx, ↓reduceDIte]
                exact cRest.contract_d y _
          }
      let invBig : PartialDrinfeldCone H (x :: rest) D →
          AttachMorCone Q₁ (incl₁.val.obj x) (incl₁.val.obj x) (-1)
            (Q₁.id (incl₁.val.obj x)) D :=
        fun cone =>
          let cRest : PartialDrinfeldCone H rest D := {
            base := cone.base
            contract := fun y hy => cone.contract y (List.mem_cons_of_mem x hy)
            contract_homog := fun y hy => cone.contract_homog y (List.mem_cons_of_mem x hy)
            contract_d := fun y hy => cone.contract_d y (List.mem_cons_of_mem x hy)
          }
          let F₁ : DgFunctor Q₁ D := eRest.invFun cRest
          have hF₁_base : compDgFunctor F₁ incl₁ = cone.base := by
            have h1 := eRest.right_inv cRest
            rw [heRest F₁] at h1
            exact congrArg PartialDrinfeldCone.base h1
          have hF₁_obj : cone.base.val.obj x = F₁.val.obj (incl₁.val.obj x) :=
            (congrArg (fun F => F.val.obj x) hF₁_base).symm
          {
            base := F₁
            img := castHom (D := D) hF₁_obj hF₁_obj (cone.contract x List.mem_cons_self)
            img_homog := by
              dsimp [RawDgCat.IsHomog]
              rw [castHom_proj (D := D)]
              congr 1
              exact cone.contract_homog x List.mem_cons_self
            img_d := by
              rw [castHom_d (D := D), cone.contract_d x List.mem_cons_self, F₁.property.map_id]
              exact castHom_id hF₁_obj
          }
      let eBig : Equiv (AttachMorCone Q₁ (incl₁.val.obj x) (incl₁.val.obj x) (-1)
          (Q₁.id (incl₁.val.obj x)) D) (PartialDrinfeldCone H (x :: rest) D) := {
        toFun := toBig
        invFun := invBig
        left_inv := fun cone => by
          apply attachMorCone_ext_gen
          · have hsub : ({
                base := (toBig cone).base
                contract := fun y hy => (toBig cone).contract y (List.mem_cons_of_mem x hy)
                contract_homog := fun y hy => (toBig cone).contract_homog y (List.mem_cons_of_mem x hy)
                contract_d := fun y hy => (toBig cone).contract_d y (List.mem_cons_of_mem x hy)
              } : PartialDrinfeldCone H rest D) = eRest.toFun cone.base := by
              apply partialDrinfeldCone_ext
              · rfl
              · intro y hy
                dsimp [toBig]
                have hne : y ≠ x := fun h => hx_not_mem (h ▸ hy)
                simp only [hne, ↓reduceDIte]
                rfl
            change eRest.invFun _ = cone.base
            rw [hsub, eRest.left_inv]
          · dsimp [invBig, toBig]
            simp only [↓reduceDIte]
            exact (castHom_heq _ _ _).trans (castHom_heq _ _ _)
        right_inv := fun cone => by
          apply partialDrinfeldCone_ext
          · dsimp [invBig, toBig]
            have h1 := eRest.right_inv ({
              base := cone.base
              contract := fun z hz => cone.contract z (List.mem_cons_of_mem x hz)
              contract_homog := fun z hz => cone.contract_homog z (List.mem_cons_of_mem x hz)
              contract_d := fun z hz => cone.contract_d z (List.mem_cons_of_mem x hz)
            } : PartialDrinfeldCone H rest D)
            exact congrArg PartialDrinfeldCone.base h1
          · intro y hy
            dsimp [invBig, toBig]
            by_cases hyx : y = x
            · simp only [hyx, ↓reduceDIte]
              refine (castHom_heq _ _ _).trans ?_
              refine (castHom_heq _ _ _).trans ?_
              subst hyx
              rfl
            · simp only [hyx, ↓reduceDIte]
              have h1 := eRest.right_inv ({
                base := cone.base
                contract := fun z hz => cone.contract z (List.mem_cons_of_mem x hz)
                contract_homog := fun z hz => cone.contract_homog z (List.mem_cons_of_mem x hz)
                contract_d := fun z hz => cone.contract_d z (List.mem_cons_of_mem x hz)
              } : PartialDrinfeldCone H rest D)
              have h2 : ∀ {c₁ c₂ : PartialDrinfeldCone H rest D}, c₁ = c₂ →
                  ∀ z (hz : z ∈ rest), HEq (c₁.contract z hz) (c₂.contract z hz) := by
                intro c₁ c₂ hc z hz; subst hc; rfl
              exact h2 h1 y ((List.mem_cons.mp hy).resolve_left hyx)
      }
      refine ⟨eStep.trans eBig, fun F => ?_⟩
      change eBig.toFun (eStep.toFun F) = _
      rw [heStep F]
      apply partialDrinfeldCone_ext
      · dsimp [eBig, toBig, attachMorRestrict]
        have h1 := heRest (compDgFunctor F stepIncl)
        exact congrArg PartialDrinfeldCone.base h1
      · intro y hy
        dsimp [eBig, toBig, attachMorRestrict, partialDrinfeldRestrict, eps₂]
        by_cases hyx : y = x
        · simp only [hyx, ↓reduceDIte]
          refine (castHom_heq _ _ _).trans ?_
          subst hyx
          rfl
        · simp only [hyx, ↓reduceDIte]
          have h1 := heRest (compDgFunctor F stepIncl)
          have h2 : ∀ {c₁ c₂ : PartialDrinfeldCone H rest D}, c₁ = c₂ →
              ∀ z (hz : z ∈ rest), HEq (c₁.contract z hz) (c₂.contract z hz) := by
            intro c₁ c₂ hc z hz; subst hc; rfl
          exact h2 h1 y ((List.mem_cons.mp hy).resolve_left hyx)

theorem contractible_of_drinfeld {R : CommRingData} {Q : RawDgCat R} (hQ : IsDgCat Q)
    {x : Q.Obj} (e : Q.Hom x x) (he_homog : Q.IsHomog (-1) e) (he_d : Q.d e = Q.id x) :
    ∀ (y : Q.Obj) (k : Int),
      (∀ u : Q.Hom x y, Q.IsHomog k u → Q.d u = Q.zero x y →
        ∃ v : Q.Hom x y, Q.IsHomog (k - 1) v ∧ Q.d v = u) ∧
      (∀ u : Q.Hom y x, Q.IsHomog k u → Q.d u = Q.zero y x →
        ∃ v : Q.Hom y x, Q.IsHomog (k - 1) v ∧ Q.d v = u) := by
  intro y k
  constructor
  · intro u hu_homog hu_closed
    refine ⟨Q.smul (signPow R k) (Q.comp u e), ?_, ?_⟩
    · have h1 := hQ.comp_homog k (-1) u e hu_homog he_homog
      have hdeg : k + (-1) = k - 1 := by omega
      rw [hdeg] at h1
      exact dg_homog_smul hQ (signPow R k) h1
    · rw [hQ.d_smul, hQ.d_comp k u e hu_homog, hu_closed, dg_comp_zero_left hQ, hQ.zero_add,
          he_d, hQ.comp_id, ← hQ.mul_smul, signPow_sq, hQ.one_smul]
  · intro u hu_homog hu_closed
    refine ⟨Q.comp e u, ?_, ?_⟩
    · have h1 := hQ.comp_homog (-1) k e u he_homog hu_homog
      have hdeg : (-1) + k = k - 1 := by omega
      rw [hdeg] at h1
      exact h1
    · rw [hQ.d_comp (-1) e u he_homog, he_d, hQ.id_comp, hu_closed,
          dg_comp_zero_right hQ, dg_smul_zero hQ, hQ.add_zero]

theorem drinfeld_part1 (R : CommRingData) (H : RawDgCat R)
    (chain : FiniteICellChain H) (inG : H.Obj → Bool) :
    ∃ (Q : RawDgCat R) (incl : DgFunctor H Q)
      (eps : ∀ (x : H.Obj), inG x = true → Q.Hom (incl.val.obj x) (incl.val.obj x)),
      IsDgCat Q ∧
      (∃ chainQ : FiniteICellChain Q,
        chainQ.objCount = chain.objCount ∧
        chainQ.cellCount = chain.cellCount + chain.countSelected inG) ∧
      IsDrinfeldQuotient H Q incl inG eps ∧
      (∀ (x : H.Obj), inG x = true → ∀ (y : Q.Obj) (k : Int),
        (∀ u : Q.Hom (incl.val.obj x) y,
          Q.IsHomog k u → Q.d u = Q.zero (incl.val.obj x) y →
          ∃ v : Q.Hom (incl.val.obj x) y, Q.IsHomog (k - 1) v ∧ Q.d v = u) ∧
        (∀ u : Q.Hom y (incl.val.obj x),
          Q.IsHomog k u → Q.d u = Q.zero y (incl.val.obj x) →
          ∃ v : Q.Hom y (incl.val.obj x), Q.IsHomog (k - 1) v ∧ Q.d v = u)) := by
  rcases chain_to_quiver chain with ⟨hH, QH, hQH, iso, _, hcnt⟩
  let xs : List H.Obj :=
    ((finList QH.Q.numObj).filter (fun i => inG (iso.invFun.val.obj i))).map iso.invFun.val.obj
  have hinv_inj : ∀ i j : Fin QH.Q.numObj,
      iso.invFun.val.obj i = iso.invFun.val.obj j → i = j := by
    intro i j h
    have h1 := congrArg iso.toFun.val.obj h
    have hr : ∀ k, iso.toFun.val.obj (iso.invFun.val.obj k) = k := fun k =>
      congrArg (fun F => F.val.obj k) iso.right_inv
    rw [hr i, hr j] at h1
    exact h1
  have hnd : xs.Nodup := by
    have hfilt : ((finList QH.Q.numObj).filter (fun i => inG (iso.invFun.val.obj i))).Nodup :=
      List.Pairwise.filter _ (nodup_finList QH.Q.numObj)
    exact List.Pairwise.map iso.invFun.val.obj (fun a b h hab => h (hinv_inj a b hab)) hfilt
  have hlen : xs.length = chain.countSelected inG := by
    dsimp [xs]
    rw [List.length_map, hcnt inG]
  have hmem : ∀ x : H.Obj, x ∈ xs ↔ inG x = true := by
    intro x
    have hl : iso.invFun.val.obj (iso.toFun.val.obj x) = x :=
      congrArg (fun F => F.val.obj x) iso.left_inv
    constructor
    · intro hx
      simp only [xs, List.mem_map, List.mem_filter] at hx
      rcases hx with ⟨i, ⟨_, hi⟩, rfl⟩
      exact hi
    · intro hx
      simp only [xs, List.mem_map, List.mem_filter]
      refine ⟨iso.toFun.val.obj x, ⟨mem_finList _, ?_⟩, hl⟩
      rw [hl]
      exact hx
  rcases attachDrinfeldList hH chain QH hQH iso xs hnd with
    ⟨Q, incl, epsL, hQ, _, ⟨chainQ, hobjQ, hcellQ⟩, hepsL_homog, hepsL_d, hUP⟩
  let eps : ∀ (x : H.Obj), inG x = true → Q.Hom (incl.val.obj x) (incl.val.obj x) :=
    fun x hx => epsL x ((hmem x).mpr hx)
  have heps_homog : ∀ x hx, Q.IsHomog (-1) (eps x hx) :=
    fun x hx => hepsL_homog x ((hmem x).mpr hx)
  have heps_d : ∀ x hx, Q.d (eps x hx) = Q.id (incl.val.obj x) :=
    fun x hx => hepsL_d x ((hmem x).mpr hx)
  refine ⟨Q, incl, eps, hQ, ⟨chainQ, hobjQ, by rw [hcellQ, hlen]⟩, ?_, ?_⟩
  · refine ⟨heps_homog, heps_d, fun D hD => ?_⟩
    rcases hUP D hD with ⟨eL, heL⟩
    let eConv : Equiv (PartialDrinfeldCone H xs D) (DrinfeldCone H inG D) := {
      toFun := fun c => {
        base := c.base
        contract := fun x hx => c.contract x ((hmem x).mpr hx)
        contract_homog := fun x hx => c.contract_homog x ((hmem x).mpr hx)
        contract_d := fun x hx => c.contract_d x ((hmem x).mpr hx)
      }
      invFun := fun c => {
        base := c.base
        contract := fun x hx => c.contract x ((hmem x).mp hx)
        contract_homog := fun x hx => c.contract_homog x ((hmem x).mp hx)
        contract_d := fun x hx => c.contract_d x ((hmem x).mp hx)
      }
      left_inv := fun c => by cases c; rfl
      right_inv := fun c => by cases c; rfl
    }
    refine ⟨eL.trans eConv, fun F => ?_⟩
    change eConv.toFun (eL.toFun F) = _
    rw [heL F]
    rfl
  · intro x hx
    exact contractible_of_drinfeld hQ (eps x hx) (heps_homog x hx) (heps_d x hx)

end DrinfeldConstruction

/-! ### Section 8: Positive & Negative Non-Degeneracy Witnesses (Parts 2 & 3) -/

section Witnesses

/-! #### 8.1 Positive Witness: `A_2 / {0}` over `intRing` -/

abbrev a2Q0 : FreeDgQuiver intRing := emptyQuiver intRing
abbrev a2Q1 : FreeDgQuiver intRing := attachObjQuiver a2Q0
abbrev a2Q2 : FreeDgQuiver intRing := attachObjQuiver a2Q1
abbrev a2X0 : Fin a2Q2.Q.numObj := ⟨0, by decide⟩
abbrev a2X1 : Fin a2Q2.Q.numObj := ⟨1, by decide⟩
abbrev a2Q : FreeDgQuiver intRing := attachMorQuiver a2Q2 a2X0 a2X1 0 FreeMod.zero

def a2Chain : FiniteICellChain a2Q.toRawDgCat :=
  let h0 : IsCellQuiver a2Q0 := isCellQuiver_emptyQuiver intRing
  let h1 : IsCellQuiver a2Q1 := isCellQuiver_attachObjQuiver a2Q0 h0
  let h2 : IsCellQuiver a2Q2 := isCellQuiver_attachObjQuiver a2Q1 h1
  let h3 : IsCellQuiver a2Q := isCellQuiver_attachMorQuiver a2Q2 h2 a2X0 a2X1 0 FreeMod.zero rfl rfl
  let c0 : FiniteICellChain a2Q0.toRawDgCat :=
    FiniteICellChain.empty a2Q0.toRawDgCat (isDgCat_freeDgQuiver a2Q0 h0) (isInitialDgCat_emptyQuiver intRing)
  let c1 : FiniteICellChain a2Q1.toRawDgCat :=
    FiniteICellChain.attachObj c0 (isDgCat_freeDgQuiver a2Q1 h1)
      (attachObjInclFunctor a2Q0) (Fin.last a2Q0.Q.numObj)
      (isAttachObjPushout_attachObjQuiver a2Q0)
  let c2 : FiniteICellChain a2Q2.toRawDgCat :=
    FiniteICellChain.attachObj c1 (isDgCat_freeDgQuiver a2Q2 h2)
      (attachObjInclFunctor a2Q1) (Fin.last a2Q1.Q.numObj)
      (isAttachObjPushout_attachObjQuiver a2Q1)
  FiniteICellChain.attachMor c2 (isDgCat_freeDgQuiver a2Q h3)
    (attachMorInclFunctor a2Q2 a2X0 a2X1 0 FreeMod.zero)
    a2X0 a2X1 0 FreeMod.zero rfl rfl
    (attachMorNewGen a2Q2 a2X0 a2X1 0 FreeMod.zero)
    (attachMorNewGen_homog a2Q2 a2X0 a2X1 0 FreeMod.zero)
    (attachMorNewGen_d a2Q2 a2X0 a2X1 0 FreeMod.zero)
    (isAttachMorPushout_attachMorQuiver a2Q2 a2X0 a2X1 0 FreeMod.zero)

def intSelfRMod : FreeMod.RMod intRing where
  M := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

theorem a2Gen_ne_zero :
    attachMorNewGen a2Q2 a2X0 a2X1 0 FreeMod.zero ≠ a2Q.toRawDgCat.zero a2X0 a2X1 := by
  intro h
  have h1 : FreeMod.liftMod intSelfRMod
      (fun (_ : Path a2Q.Q a2X0 a2X1) => (1 : Int))
      (attachMorNewGen a2Q2 a2X0 a2X1 0 FreeMod.zero) =
      FreeMod.liftMod intSelfRMod
      (fun (_ : Path a2Q.Q a2X0 a2X1) => (1 : Int))
      (FreeMod.zero : FreeMod intRing (Path a2Q.Q a2X0 a2X1)) :=
    congrArg (FreeMod.liftMod intSelfRMod (fun _ => (1 : Int))) h
  have hcast : ∀ {a₁ a₂ b₁ b₂ : Fin a2Q.Q.numObj}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Path a2Q.Q a₁ b₁),
      FreeMod.liftMod intSelfRMod (fun (_ : Path a2Q.Q a₂ b₂) => (1 : Int))
        (castHom (D := a2Q.toRawDgCat) ha hb (FreeMod.single p intRing.one)) = (1 : Int) := by
    intro a₁ a₂ b₁ b₂ ha hb p
    subst ha; subst hb
    exact FreeMod.liftMod_single_one intSelfRMod (fun _ => (1 : Int)) p
  have h2 : FreeMod.liftMod intSelfRMod
      (fun (_ : Path a2Q.Q a2X0 a2X1) => (1 : Int))
      (attachMorNewGen a2Q2 a2X0 a2X1 0 FreeMod.zero) = (1 : Int) := by
    dsimp [attachMorNewGen]
    exact hcast _ _ _
  rw [h2] at h1
  exact Int.one_ne_zero h1

/-- Two-object target dg-category over `intRing`:
    `false` is a zero object (`End(false) = 0`), `true` has `End(true) = Int` in degree `0` with `d = 0`. -/
def twoObjTarget : RawDgCat intRing where
  Obj := Bool
  Hom := fun a b => { v : Int // (a = true ∧ b = true) ∨ v = 0 }
  zero := fun _ _ => ⟨0, Or.inr rfl⟩
  add := fun f g => ⟨f.val + g.val, by
    rcases f.property with h | hf
    · exact Or.inl h
    · rcases g.property with h | hg
      · exact Or.inl h
      · exact Or.inr (by rw [hf, hg]; rfl)⟩
  neg := fun f => ⟨-f.val, by
    rcases f.property with h | hf
    · exact Or.inl h
    · exact Or.inr (by rw [hf]; rfl)⟩
  smul := fun (r : Int) f => ⟨r * f.val, by
    rcases f.property with h | hf
    · exact Or.inl h
    · exact Or.inr (by rw [hf, Int.mul_zero])⟩
  proj := fun k f => ⟨if k = 0 then f.val else 0, by
    split
    · exact f.property
    · exact Or.inr rfl⟩
  id := fun a => ⟨if a = true then 1 else 0, by
    cases a
    · exact Or.inr rfl
    · exact Or.inl ⟨rfl, rfl⟩⟩
  comp := fun {x y z} f g => ⟨f.val * g.val, by
    rcases f.property with ⟨_, hz⟩ | hf
    · rcases g.property with ⟨hx, _⟩ | hg
      · exact Or.inl ⟨hx, hz⟩
      · exact Or.inr (by rw [hg, Int.mul_zero])
    · exact Or.inr (by rw [hf, Int.zero_mul])⟩
  d := fun _ => ⟨0, Or.inr rfl⟩

theorem isDgCat_twoObjTarget : IsDgCat twoObjTarget where
  add_assoc := fun f g h => Subtype.ext (Int.add_assoc f.val g.val h.val)
  zero_add := fun f => Subtype.ext (Int.zero_add f.val)
  add_zero := fun f => Subtype.ext (Int.add_zero f.val)
  add_left_neg := fun f => Subtype.ext (Int.add_left_neg f.val)
  add_comm := fun f g => Subtype.ext (Int.add_comm f.val g.val)
  smul_add := fun r f g => Subtype.ext (Int.mul_add r f.val g.val)
  add_smul := fun r s f => Subtype.ext (Int.add_mul r s f.val)
  mul_smul := fun r s f => Subtype.ext (Int.mul_assoc r s f.val)
  one_smul := fun f => Subtype.ext (Int.one_mul f.val)
  proj_add := fun k f g => Subtype.ext (by dsimp [twoObjTarget]; split <;> rfl)
  proj_smul := fun k r f => Subtype.ext (by dsimp [twoObjTarget]; split; rfl; exact (Int.mul_zero r).symm)
  proj_idem := fun k f => Subtype.ext (by dsimp [twoObjTarget]; split <;> rfl)
  proj_orth := fun m n f h => Subtype.ext (by
    dsimp [twoObjTarget]
    by_cases hm : m = 0
    · have hn : n ≠ 0 := fun h0 => h (hm.trans h0.symm)
      simp [hm, hn]
    · simp [hm])
  deg_ext := fun f g h => Subtype.ext (by
    have h0 := congrArg Subtype.val (h 0)
    dsimp [twoObjTarget] at h0
    exact h0)
  comp_assoc := fun f g h => Subtype.ext (Int.mul_assoc f.val g.val h.val)
  id_comp := fun {x y} f => Subtype.ext (by
    dsimp [twoObjTarget]
    cases y
    · rcases f.property with ⟨_, h⟩ | hf
      · exact nomatch h
      · rw [hf]; rfl
    · exact Int.one_mul f.val)
  comp_id := fun {x y} f => Subtype.ext (by
    dsimp [twoObjTarget]
    cases x
    · rcases f.property with ⟨h, _⟩ | hf
      · exact nomatch h
      · rw [hf]; rfl
    · exact Int.mul_one f.val)
  comp_add_left := fun f g h => Subtype.ext (Int.add_mul f.val g.val h.val)
  comp_add_right := fun f g h => Subtype.ext (Int.mul_add f.val g.val h.val)
  comp_smul_left := fun r f g => Subtype.ext (Int.mul_assoc r f.val g.val)
  comp_smul_right := fun r f g => Subtype.ext (by
    let r' : Int := r
    change f.val * (r' * g.val) = r' * (f.val * g.val)
    rw [← Int.mul_assoc, Int.mul_comm f.val r', Int.mul_assoc])
  id_homog := fun _ => Subtype.ext rfl
  comp_homog := fun m n f g hf hg => by
    dsimp [RawDgCat.IsHomog, twoObjTarget] at hf hg ⊢
    apply Subtype.ext
    dsimp
    by_cases hmn : m + n = 0
    · simp [hmn]
    · by_cases hm : m = 0
      · have hn : n ≠ 0 := by omega
        have hgv : g.val = 0 := by
          have := congrArg Subtype.val hg; dsimp at this; simp [hn] at this; exact this.symm
        simp [hmn, hgv]
      · have hfv : f.val = 0 := by
          have := congrArg Subtype.val hf; dsimp at this; simp [hm] at this; exact this.symm
        simp [hmn, hfv]
  d_add := fun _ _ => Subtype.ext rfl
  d_smul := fun r _ => Subtype.ext (by let r' : Int := r; change (0 : Int) = r' * 0; exact (Int.mul_zero r').symm)
  d_d := fun _ => Subtype.ext rfl
  d_homog := fun _ _ _ => Subtype.ext (by dsimp [twoObjTarget]; split <;> rfl)
  d_comp := fun m f g _ => Subtype.ext (by
    let s : Int := signPow intRing m
    change (0 : Int) = 0 * g.val + s * (f.val * 0)
    simp [Int.zero_mul, Int.mul_zero])

theorem positive_witness_part2 :
    ∃ (H : RawDgCat intRing) (_ : FiniteICellChain H)
      (x₀ x₁ : H.Obj) (g : H.Hom x₀ x₁) (inG : H.Obj → Bool),
      x₀ ≠ x₁ ∧
      H.IsHomog 0 g ∧ H.d g = H.zero x₀ x₁ ∧ g ≠ H.zero x₀ x₁ ∧
      inG x₀ = true ∧ inG x₁ = false ∧
      ∀ (Q : RawDgCat intRing) (incl : DgFunctor H Q)
        (eps : ∀ (x : H.Obj), inG x = true → Q.Hom (incl.val.obj x) (incl.val.obj x)),
        IsDgCat Q → IsDrinfeldQuotient H Q incl inG eps →
        (∃ e : Q.Hom (incl.val.obj x₀) (incl.val.obj x₀),
          Q.IsHomog (-1) e ∧ Q.d e = Q.id (incl.val.obj x₀)) ∧
        (¬ ∃ e : Q.Hom (incl.val.obj x₁) (incl.val.obj x₁),
          Q.IsHomog (-1) e ∧ Q.d e = Q.id (incl.val.obj x₁)) := by
  let inG : a2Q.toRawDgCat.Obj → Bool := fun i => decide (i = a2X0)
  let g : a2Q.toRawDgCat.Hom a2X0 a2X1 := attachMorNewGen a2Q2 a2X0 a2X1 0 FreeMod.zero
  refine ⟨a2Q.toRawDgCat, a2Chain, a2X0, a2X1, g, inG,
    by decide,
    attachMorNewGen_homog a2Q2 a2X0 a2X1 0 FreeMod.zero,
    attachMorNewGen_d a2Q2 a2X0 a2X1 0 FreeMod.zero,
    a2Gen_ne_zero,
    by decide, by decide, ?_⟩
  intro Q incl eps _ hDrinf
  rcases hDrinf with ⟨heps_homog, heps_d, hUP⟩
  constructor
  · exact ⟨eps a2X0 (by decide), heps_homog a2X0 (by decide), heps_d a2X0 (by decide)⟩
  · rintro ⟨e, _, he_d⟩
    rcases hUP twoObjTarget isDgCat_twoObjTarget with ⟨eT, heT⟩
    let fobj : Fin a2Q.Q.numObj → twoObjTarget.Obj := fun i => decide (i = a2X1)
    let fgen : ∀ i : Fin a2Q.Q.numGen,
        twoObjTarget.Hom (fobj (a2Q.Q.gen i).src) (fobj (a2Q.Q.gen i).tgt) :=
      fun _ => twoObjTarget.zero _ _
    have hfgen_homog : ∀ i, twoObjTarget.IsHomog (a2Q.Q.gen i).deg (fgen i) :=
      fun _ => Subtype.ext (by dsimp [fgen, twoObjTarget]; split <;> rfl)
    have hfgen_d : ∀ i, twoObjTarget.d (fgen i) =
        evalFreeMod isDgCat_twoObjTarget fobj fgen (a2Q.bdry i) := by
      intro i
      refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
      have hb := attachMorQuiver_bdry_last a2Q2 a2X0 a2X1 0 FreeMod.zero
      apply eq_of_heq
      refine (heq_of_eq rfl : HEq (twoObjTarget.d (fgen (Fin.last 0))) (twoObjTarget.zero _ _)).trans ?_
      have hev := evalFreeMod_heq_hom (Q := a2Q.Q) isDgCat_twoObjTarget fobj fgen
        (by decide) (by decide) hb
      exact hev.symm
    let baseF : DgFunctor a2Q.toRawDgCat twoObjTarget :=
      mkQuiverFunctor a2Q isDgCat_twoObjTarget fobj fgen hfgen_homog hfgen_d
    let cone : DrinfeldCone a2Q.toRawDgCat inG twoObjTarget := {
      base := baseF
      contract := fun x _ => twoObjTarget.zero (baseF.val.obj x) (baseF.val.obj x)
      contract_homog := fun _ _ => Subtype.ext rfl
      contract_d := fun x hx => by
        have hx0 : x = a2X0 := of_decide_eq_true hx
        subst hx0
        exact Subtype.ext rfl
    }
    let F : DgFunctor Q twoObjTarget := eT.invFun cone
    have hF_base : compDgFunctor F incl = baseF := by
      have h1 := eT.right_inv cone
      rw [heT F] at h1
      exact congrArg DrinfeldCone.base h1
    have hFx1 : F.val.obj (incl.val.obj a2X1) = true := by
      have h1 := congrArg (fun G => G.val.obj a2X1) hF_base
      exact h1
    have h01 : twoObjTarget.d (F.val.map e) = twoObjTarget.id (F.val.obj (incl.val.obj a2X1)) := by
      rw [← F.property.map_d, he_d, F.property.map_id]
    have hval := congrArg Subtype.val h01
    let b : Bool := F.val.obj (incl.val.obj a2X1)
    change (0 : Int) = (if b = true then 1 else 0) at hval
    have hb : b = true := hFx1
    rw [hb] at hval
    exact Int.zero_ne_one hval

/-! #### 8.2 Negative Witness: `natDiscreteRawDgCat` -/

theorem isDgCat_natDiscreteRawDgCat : IsDgCat natDiscreteRawDgCat where
  add_assoc := fun f g h => Subtype.ext (Int.add_assoc f.val g.val h.val)
  zero_add := fun f => Subtype.ext (Int.zero_add f.val)
  add_zero := fun f => Subtype.ext (Int.add_zero f.val)
  add_left_neg := fun f => Subtype.ext (Int.add_left_neg f.val)
  add_comm := fun f g => Subtype.ext (Int.add_comm f.val g.val)
  smul_add := fun r f g => Subtype.ext (Int.mul_add r f.val g.val)
  add_smul := fun r s f => Subtype.ext (Int.add_mul r s f.val)
  mul_smul := fun r s f => Subtype.ext (Int.mul_assoc r s f.val)
  one_smul := fun f => Subtype.ext (Int.one_mul f.val)
  proj_add := fun k f g => Subtype.ext (by dsimp [natDiscreteRawDgCat]; split <;> rfl)
  proj_smul := fun k r f => Subtype.ext (by dsimp [natDiscreteRawDgCat]; split; rfl; exact (Int.mul_zero r).symm)
  proj_idem := fun k f => Subtype.ext (by dsimp [natDiscreteRawDgCat]; split <;> rfl)
  proj_orth := fun m n f h => Subtype.ext (by
    dsimp [natDiscreteRawDgCat]
    by_cases hm : m = 0
    · have hn : n ≠ 0 := fun h0 => h (hm.trans h0.symm)
      simp [hm, hn]
    · simp [hm])
  deg_ext := fun f g h => Subtype.ext (by
    have h0 := congrArg Subtype.val (h 0)
    dsimp [natDiscreteRawDgCat] at h0
    exact h0)
  comp_assoc := fun f g h => Subtype.ext (Int.mul_assoc f.val g.val h.val)
  id_comp := fun f => Subtype.ext (Int.one_mul f.val)
  comp_id := fun f => Subtype.ext (Int.mul_one f.val)
  comp_add_left := fun f g h => Subtype.ext (Int.add_mul f.val g.val h.val)
  comp_add_right := fun f g h => Subtype.ext (Int.mul_add f.val g.val h.val)
  comp_smul_left := fun r f g => Subtype.ext (Int.mul_assoc r f.val g.val)
  comp_smul_right := fun r f g => Subtype.ext (by
    let r' : Int := r
    change f.val * (r' * g.val) = r' * (f.val * g.val)
    rw [← Int.mul_assoc, Int.mul_comm f.val r', Int.mul_assoc])
  id_homog := fun _ => Subtype.ext rfl
  comp_homog := fun m n f g hf hg => by
    dsimp [RawDgCat.IsHomog, natDiscreteRawDgCat] at hf hg ⊢
    apply Subtype.ext
    dsimp
    by_cases hmn : m + n = 0
    · simp [hmn]
    · by_cases hm : m = 0
      · have hn : n ≠ 0 := by omega
        have hgv : g.val = 0 := by
          have := congrArg Subtype.val hg; dsimp at this; simp [hn] at this; exact this.symm
        simp [hmn, hgv]
      · have hfv : f.val = 0 := by
          have := congrArg Subtype.val hf; dsimp at this; simp [hm] at this; exact this.symm
        simp [hmn, hfv]
  d_add := fun _ _ => Subtype.ext rfl
  d_smul := fun r _ => Subtype.ext (by let r' : Int := r; change (0 : Int) = r' * 0; exact (Int.mul_zero r').symm)
  d_d := fun _ => Subtype.ext rfl
  d_homog := fun _ _ _ => Subtype.ext (by dsimp [natDiscreteRawDgCat]; split <;> rfl)
  d_comp := fun m f g _ => Subtype.ext (by
    let s : Int := signPow intRing m
    change (0 : Int) = 0 * g.val + s * (f.val * 0)
    simp [Int.zero_mul, Int.mul_zero])

theorem le_foldr_max (l : List Nat) (a : Nat) (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => exact nomatch ha
  | cons b rest ih =>
      dsimp [List.foldr]
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact Nat.le_max_left a (rest.foldr max 0)
      · exact Nat.le_trans (ih hrest) (Nat.le_max_right b (rest.foldr max 0))

theorem negative_witness_part3 :
    IsDgCat natDiscreteRawDgCat ∧
    ∀ (H : RawDgCat intRing), FiniteICellChain H →
      ∀ (F : DgFunctor H natDiscreteRawDgCat),
        ∃ n : Nat, ∀ x : H.Obj, F.val.obj x ≠ n := by
  refine ⟨isDgCat_natDiscreteRawDgCat, fun H chain F => ?_⟩
  rcases chain_to_quiver chain with ⟨_, QH, _, iso, _, _⟩
  let objNat : H.Obj → Nat := fun x => F.val.obj x
  let vals : List Nat := (finList QH.Q.numObj).map (fun i => objNat (iso.invFun.val.obj i))
  refine ⟨vals.foldr max 0 + 1, fun x hx => ?_⟩
  have hmem : objNat x ∈ vals := by
    dsimp [vals]
    rw [List.mem_map]
    refine ⟨iso.toFun.val.obj x, mem_finList _, ?_⟩
    have hl : iso.invFun.val.obj (iso.toFun.val.obj x) = x :=
      congrArg (fun G => G.val.obj x) iso.left_inv
    rw [hl]
  have hle : objNat x ≤ vals.foldr max 0 := le_foldr_max vals (objNat x) hmem
  have hx' : objNat x = vals.foldr max 0 + 1 := hx
  omega

end Witnesses

end OMA.P_mo_263365

theorem OMA.solution : type_of% @OMA.S_mo_263365.main :=
  ⟨OMA.P_mo_263365.drinfeld_part1,
   OMA.P_mo_263365.positive_witness_part2,
   OMA.P_mo_263365.negative_witness_part3⟩
