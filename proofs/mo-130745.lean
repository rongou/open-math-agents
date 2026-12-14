import OMAStatements.S_mo_130745
import Mathlib

open OMA.S_mo_130745

namespace OMA.P_mo_130745

lemma trans_append {C : SmallCat} {φ : DiscreteFibration C} (L : LocalSystemStructure φ)
    {a b c : C.Obj} (p : ZigZag C a b) (q : ZigZag C b c) (x : φ.obj c) :
    transport L (p.append q) x = transport L p (transport L q x) := by
  induction p with
  | nil => rfl
  | fwd u p ih => simp only [ZigZag.append, transport, ih]
  | bwd u p ih => simp only [ZigZag.append, transport, ih]

lemma trans_lr {C : SmallCat} {φ : DiscreteFibration C} (L : LocalSystemStructure φ)
    {a b : C.Obj} (p : ZigZag C a b) (x : φ.obj a) :
    transport L p (transport L p.rev x) = x := by
  induction p with
  | nil => rfl
  | fwd u p ih =>
    simp only [ZigZag.rev, trans_append, transport, ih, L.right_inv]
  | bwd u p ih =>
    simp only [ZigZag.rev, trans_append, transport, ih, L.left_inv]

lemma trans_rl {C : SmallCat} {φ : DiscreteFibration C} (L : LocalSystemStructure φ)
    {a b : C.Obj} (p : ZigZag C a b) (x : φ.obj b) :
    transport L p.rev (transport L p x) = x := by
  induction p with
  | nil => rfl
  | fwd u p ih =>
    simp only [ZigZag.rev, trans_append, transport, L.left_inv, ih]
  | bwd u p ih =>
    simp only [ZigZag.rev, trans_append, transport, L.right_inv, ih]

lemma projectPath {C : SmallCat} {φ : DiscreteFibration C} (L : LocalSystemStructure φ)
    {a b : (grothCat φ).Obj} (r : ZigZag (grothCat φ) a b) :
    ∃ p : ZigZag C a.1 b.1, transport L p b.2 = a.2 := by
  induction r with
  | nil => exact ⟨.nil _, rfl⟩
  | fwd u r ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.fwd u.1 p, by rw [transport, hp]; exact u.2⟩
  | bwd u r ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨.bwd u.1 p, ?_⟩
    rw [transport, hp]
    exact (congrArg (L.invMap u.1) u.2).symm.trans (L.left_inv u.1 _)

lemma liftPath {C : SmallCat} {φ : DiscreteFibration C} (L : LocalSystemStructure φ)
    {a b : C.Obj} (p : ZigZag C a b) (y : φ.obj b) :
    SameComp (grothCat φ) ⟨a, transport L p y⟩ ⟨b, y⟩ := by
  induction p with
  | nil => exact ⟨.nil _⟩
  | fwd u p ih =>
    obtain ⟨r⟩ := ih y
    exact ⟨.fwd ⟨u, rfl⟩ r⟩
  | bwd u p ih =>
    obtain ⟨r⟩ := ih y
    exact ⟨.bwd ⟨u, L.right_inv u _⟩ r⟩

lemma orbit {C : SmallCat} {φ : DiscreteFibration C} (L : LocalSystemStructure φ)
    (a b : (grothCat φ).Obj) :
    SameComp (grothCat φ) a b ↔ ∃ p : ZigZag C a.1 b.1, transport L p b.2 = a.2 := by
  constructor
  · rintro ⟨r⟩
    exact projectPath L r
  · rcases a with ⟨a, x⟩
    rcases b with ⟨b, y⟩
    rintro ⟨p, hp⟩
    change ZigZag C a b at p
    change transport L p y = x at hp
    subst x
    exact liftPath L p y

def negCat : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp f := rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

def negFib : DiscreteFibration negCat where
  obj _ := Bool
  map u x := u && x
  map_id x := rfl
  map_comp u v x := by cases u <;> cases v <;> cases x <;> rfl

def bop (u v : Bool) : Bool := if u then !v else v

def posCat : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp := bop
  id_comp f := rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

def posFib : DiscreteFibration posCat where
  obj _ := Bool
  map := bop
  map_id x := rfl
  map_comp u v x := by cases u <;> cases v <;> cases x <;> rfl

def posLocal : LocalSystemStructure posFib where
  invMap := bop
  left_inv u x := by cases u <;> cases x <;> rfl
  right_inv u x := by cases u <;> cases x <;> rfl

def trivFib : DiscreteFibration posCat where
  obj _ := Bool
  map _ x := x
  map_id _ := rfl
  map_comp _ _ _ := rfl

def trivLocal : LocalSystemStructure trivFib where
  invMap _ x := x
  left_inv _ _ := rfl
  right_inv _ _ := rfl

lemma trivTrans {a b : posCat.Obj} (p : ZigZag posCat a b) (x : Bool) :
    transport trivLocal p x = x := by
  induction p with
  | nil => rfl
  | fwd u p ih => exact ih
  | bwd u p ih => exact ih

end OMA.P_mo_130745

open OMA.P_mo_130745

theorem OMA.solution : type_of% @OMA.S_mo_130745.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C φ L
    exact ⟨trans_append L, trans_lr L, trans_rl L⟩
  · intro C φ act ext lr rl c c' u
    let p : ZigZag C c c' := .fwd u (.nil c')
    constructor
    · intro x y h
      have hx := rl p x
      have hy := rl p y
      change act p.rev (act (.fwd u (.nil c')) x) = x at hx
      change act p.rev (act (.fwd u (.nil c')) y) = y at hy
      rw [ext, h] at hx
      rw [ext] at hy
      exact hx.symm.trans hy
    · intro y
      refine ⟨act p.rev y, ?_⟩
      have h := lr p y
      change act (.fwd u (.nil c')) (act p.rev y) = y at h
      rwa [ext] at h
  · intro C φ L a b
    exact orbit L a b
  · intro C φ L c0 c c' p q x y
    constructor
    · intro h
      obtain ⟨r, hr⟩ := (orbit L _ _).mp h
      refine ⟨p.append (r.append q.rev), ?_⟩
      change transport L r y = x at hr
      rw [trans_append, trans_append, trans_rl, hr]
    · rintro ⟨γ, hγ⟩
      apply (orbit L _ _).mpr
      refine ⟨p.rev.append (γ.append q), ?_⟩
      change transport L (p.rev.append (γ.append q)) y = x
      rw [trans_append, trans_append, hγ, trans_rl]
  · refine ⟨negCat, negFib, ?_, ?_, (), false, true, by change (false : Bool) ≠ true; decide, ?_⟩
    · intro a b
      exact ⟨.fwd true (.nil b)⟩
    · intro h
      have he := (h (c := ()) (c' := ()) false).1 false true rfl
      exact Bool.noConfusion he
    · exact ⟨.fwd ⟨false, rfl⟩ (.nil _)⟩
  · refine ⟨posCat, (), ?_, ?_⟩
    · exact ⟨posFib, posLocal, false, true, by change (false : Bool) ≠ true; decide, ⟨.fwd ⟨true, rfl⟩ (.nil _)⟩⟩
    · refine ⟨trivFib, trivLocal, false, true, by change (false : Bool) ≠ true; decide, ?_⟩
      intro h
      obtain ⟨p, hp⟩ := (orbit trivLocal _ _).mp h
      change transport trivLocal p true = false at hp
      rw [trivTrans] at hp
      exact Bool.noConfusion hp
