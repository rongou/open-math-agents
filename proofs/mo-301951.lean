import OMAStatements.S_mo_301951
import Mathlib

open OMA.S_mo_301951

namespace OMA.P_mo_301951

theorem funextCat {C D : SmallCat} (F G : CatFunctor C D)
    (ho : F.obj = G.obj)
    (hm : ∀ (x y : C.Obj) (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with
  | mk fo fm fi fc =>
    cases G with
    | mk go gm gi gc =>
      change fo = go at ho
      subst go
      have h : @fm = @gm := by
        funext x y f
        exact eq_of_heq (hm x y f)
      subst gm
      rfl

def move {D : SmallCat} {a b c d : D.Obj} (h : a = c) (k : b = d)
    (f : D.Hom a b) : D.Hom c d := h ▸ k ▸ f

theorem move_heq {D : SmallCat} {a b c d : D.Obj} (h : a = c) (k : b = d)
    (f : D.Hom a b) : HEq (move (D := D) h k f) f := by
  subst c; subst d; rfl

theorem move_inv {D : SmallCat} {a b c : D.Obj} (k : b = c)
    (u : D.Hom a b) (v : D.Hom b a) (h : D.comp v u = D.id a) :
    D.comp (move k rfl v) (move rfl k u) = D.id a := by
  subst c; exact h

theorem move_inv' {D : SmallCat} {a b c : D.Obj} (k : b = c)
    (u : D.Hom a b) (v : D.Hom b a) (h : D.comp u v = D.id b) :
    D.comp (move rfl k u) (move k rfl v) = D.id c := by
  subst c; exact h

def conjFunctor {B D : SmallCat} (G : CatFunctor B D) (X : B.Obj → D.Obj)
    (u : ∀ b, D.Hom (X b) (G.obj b)) (v : ∀ b, D.Hom (G.obj b) (X b))
    (hu : ∀ b, D.comp (v b) (u b) = D.id (X b))
    (hv : ∀ b, D.comp (u b) (v b) = D.id (G.obj b)) : CatFunctor B D where
  obj := X
  map := fun {x y} f => D.comp (v y) (D.comp (G.map f) (u x))
  map_id := fun x => by rw [G.map_id, D.id_comp, hu]
  map_comp := fun {x y z} g f => by
    simp only [G.map_comp, D.comp_assoc]
    rw [← D.comp_assoc (u y) (v y), hv, D.id_comp]

theorem conj_heq {D : SmallCat} {a a' b b' c d : D.Obj}
    (ha : a = a') (hb : b = b') (u : D.Hom a c) (u' : D.Hom a' c)
    (v : D.Hom d b) (v' : D.Hom d b') (f : D.Hom c d)
    (hu : HEq u u') (hv : HEq v v') :
    HEq (D.comp v (D.comp f u)) (D.comp v' (D.comp f u')) := by
  subst a'; subst b'
  cases eq_of_heq hu
  cases eq_of_heq hv
  rfl

theorem dep_heq {α : Type} {β : α → Type} (f : ∀ a, β a)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

theorem cancel_conj {D : SmallCat} {a b c : D.Obj}
    (v : D.Hom c b) (u : D.Hom b c) (f : D.Hom a b)
    (h : D.comp v u = D.id b) : D.comp v (D.comp u f) = f := by
  rw [← D.comp_assoc, h, D.id_comp]

theorem rectify (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B)
    (F : CatFunctor A M) (Gbar : CatFunctor B M) (hi : IsBijectiveOnObj i)
    (eta : LevelwiseHtpyEquiv H i F Gbar) :
    ∃ E : CatFunctor B (HoCat M H), funComp E i = funComp (hoProj M H) F := by
  obtain ⟨j, hj, hj'⟩ := hi
  let D := HoCat M H
  let p := hoProj M H
  let G := funComp p Gbar
  let X : B.Obj → D.Obj := fun b => F.obj (j b)
  let U (a : A.Obj) : D.Hom (F.obj a) (G.obj (i.obj a)) := p.map (eta.toHom a)
  let V (a : A.Obj) : D.Hom (G.obj (i.obj a)) (F.obj a) := p.map (eta.invHom a)
  have UV (a : A.Obj) : D.comp (U a) (V a) = D.id (G.obj (i.obj a)) :=
    Quotient.sound (eta.to_comp_inv a)
  have VU (a : A.Obj) : D.comp (V a) (U a) = D.id (F.obj a) :=
    Quotient.sound (eta.inv_comp_to a)
  let u (b : B.Obj) : D.Hom (X b) (G.obj b) := move rfl (congrArg G.obj (hj' b)) (U (j b))
  let v (b : B.Obj) : D.Hom (G.obj b) (X b) := move (congrArg G.obj (hj' b)) rfl (V (j b))
  let E := conjFunctor G X u v
    (fun b => move_inv (congrArg G.obj (hj' b)) (U (j b)) (V (j b)) (VU (j b)))
    (fun b => move_inv' (congrArg G.obj (hj' b)) (U (j b)) (V (j b)) (UV (j b)))
  refine ⟨E, funextCat _ _ (funext fun a => congrArg F.obj (hj a)) ?_⟩
  intro x y f
  have hu : HEq (u (i.obj x)) (U x) := (move_heq (D := D) _ _ _).trans (dep_heq U (hj x))
  have hv : HEq (v (i.obj y)) (V y) := (move_heq (D := D) _ _ _).trans (dep_heq V (hj y))
  have hn : D.comp (U y) (p.map (F.map f)) = D.comp (G.map (i.map f)) (U x) :=
    Quotient.sound (eta.natural_ho f)
  have h₁ := conj_heq (D := D) (congrArg F.obj (hj x)) (congrArg F.obj (hj y))
    _ _ _ _ (G.map (i.map f)) hu hv
  have h₂ : D.comp (V y) (D.comp (G.map (i.map f)) (U x)) = p.map (F.map f) := by
    exact (congrArg (fun k => D.comp (V y) k) hn.symm).trans
      (cancel_conj (D := D) (V y) (U y) (p.map (F.map f)) (VU y))
  exact h₁.trans (heq_of_eq h₂)

abbrev monCat (T : Type) [AddMonoid T] : SmallCat where
  Obj := Unit
  Hom := fun _ _ => T
  id := fun _ => 0
  comp := fun g f => g + f
  id_comp := zero_add
  comp_id := add_zero
  comp_assoc := add_assoc

abbrev monFun {T S : Type} [AddMonoid T] [AddMonoid S] (f : T →+ S) :
    CatFunctor (monCat T) (monCat S) where
  obj := fun _ => ()
  map := f
  map_id := fun _ => f.map_zero
  map_comp := f.map_add

def twice : Nat →+ Nat where
  toFun := fun n => 2 * n
  map_zero' := rfl
  map_add' := Nat.mul_add 2

def pos : Nat →+ (Nat × Nat) where
  toFun := fun n => (2 * n, n)
  map_zero' := rfl
  map_add' := fun x y => by ext <;> simp [Nat.mul_add]

def neg : Nat →+ (Nat × Nat) where
  toFun := fun n => (n, 0)
  map_zero' := rfl
  map_add' := fun x y => by ext <;> simp

def R : HomotopyRel (monCat (Nat × Nat)) where
  rel := fun f g => f.1 = g.1
  refl := fun _ => rfl
  symm := Eq.symm
  trans := Eq.trans
  comp_compat := fun h k => congrArg₂ Nat.add h k

theorem props : IsFaithful (monFun twice) ∧ ¬ IsFull (monFun twice) ∧
    IsBijectiveOnObj (monFun twice) ∧ IsNonTrivialHtpyCat _ R := by
  refine ⟨?_, ?_, ⟨id, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y f g h
    change Nat at f g
    change 2 * f = 2 * g at h
    change f = g
    omega
  · intro h
    obtain ⟨f, hf⟩ := h (X := ()) (Y := ()) 1
    change Nat at f
    change 2 * f = 1 at hf
    omega
  · intro x; cases x; rfl
  · intro x; cases x; rfl
  · exact ⟨(), (), (0, 0), (0, 1), by decide, rfl⟩
  · exact ⟨(), (), (0, 0), (1, 0), by change ¬ (0 : Nat) = 1; decide⟩

theorem root {A B M : SmallCat} {i : CatFunctor A B} {F : CatFunctor A M}
    (E : CatFunctor B M) (hE : funComp E i = F)
    (a : A.Obj) (f : A.Hom a a) (g : B.Hom (i.obj a) (i.obj a))
    (h : B.comp g g = i.map f) :
    ∃ k : M.Hom (F.obj a) (F.obj a), M.comp k k = F.map f := by
  subst F
  exact ⟨E.map g, by
    change M.comp (E.map g) (E.map g) = E.map (i.map f)
    rw [← E.map_comp, h]⟩

def liftPos : CatFunctor (monCat Nat) (HoCat (monCat (Nat × Nat)) R) :=
  funComp (hoProj _ R) (monFun neg)

theorem posExt : funComp liftPos (monFun twice) = funComp (hoProj _ R) (monFun pos) := by
  refine funextCat _ _ rfl ?_
  intro x y f
  apply heq_of_eq
  apply Quotient.sound
  rfl

theorem noPosExt : ¬ ∃ E : CatFunctor (monCat Nat) (monCat (Nat × Nat)),
    funComp E (monFun twice) = monFun pos := by
  rintro ⟨E, hE⟩
  obtain ⟨k, hk⟩ := root E hE () 1 1 rfl
  have h := congrArg Prod.snd hk
  change k.2 + k.2 = 1 at h
  omega

theorem noNegExt : ¬ ∃ E : CatFunctor (monCat Nat) (HoCat (monCat (Nat × Nat)) R),
    funComp E (monFun twice) = funComp (hoProj _ R) (monFun neg) := by
  rintro ⟨E, hE⟩
  obtain ⟨k, hk⟩ := root E hE () 1 1 rfl
  obtain ⟨l, rfl⟩ := Quotient.exists_rep k
  have h := Quotient.exact hk
  change l.1 + l.1 = 1 at h
  omega

end OMA.P_mo_301951

open OMA.P_mo_301951

theorem OMA.solution : type_of% @OMA.S_mo_301951.main := by
  refine ⟨rectify, ?_, ?_, ?_⟩
  · intro A B M H i F
    refine ⟨?_, fun E h => root E h⟩
    intro E h
    subst F
    rfl
  · exact ⟨_, _, _, R, monFun twice, monFun pos, props.1, props.2.1, props.2.2.1,
      props.2.2.2, noPosExt, liftPos, posExt, (), (), 0, 1,
      fun h => Nat.zero_ne_one (Quotient.exact h)⟩
  · exact ⟨_, _, _, R, monFun twice, monFun neg, props.1, props.2.1, props.2.2.1,
      props.2.2.2, noNegExt⟩
