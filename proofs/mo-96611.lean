import OMAStatements.S_mo_96611
import Mathlib.Tactic

open OMA.S_mo_96611

namespace OMA.P_mo_96611

def Can {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b}
    (α : C.Two f g) : Prop :=
  ∃ h : f = g, α = castTwo rfl h (C.id2 f)

theorem can_id {C : StrictTwoCat} {a b : C.Obj} (f : C.Hom a b) :
    Can (C.id2 f) := ⟨rfl, rfl⟩

theorem can_cast {C : StrictTwoCat} {a b : C.Obj} {f g f' g' : C.Hom a b}
    {α : C.Two f g} (hf : f = f') (hg : g = g') (h : Can α) :
    Can (castTwo hf hg α) := by
  cases hf; cases hg
  exact h

theorem can_v {C : StrictTwoCat} {a b : C.Obj} {f g h : C.Hom a b}
    {α : C.Two f g} {β : C.Two g h} (ha : Can α) (hb : Can β) :
    Can (C.vcomp β α) := by
  obtain ⟨e, rfl⟩ := ha
  cases e
  obtain ⟨e, rfl⟩ := hb
  cases e
  simpa only [castTwo, C.vcomp_id_left] using can_id f

theorem can_h {C : StrictTwoCat} {a b c : C.Obj}
    {f f' : C.Hom a b} {g g' : C.Hom b c} {α : C.Two f f'} {β : C.Two g g'}
    (ha : Can α) (hb : Can β) : Can (C.hcomp β α) := by
  obtain ⟨e, rfl⟩ := ha
  cases e
  obtain ⟨e, rfl⟩ := hb
  cases e
  simpa only [castTwo, C.hcomp_id] using can_id (C.comp1 g f)

theorem can_eq {C : StrictTwoCat} {a b : C.Obj} {f g : C.Hom a b}
    {α β : C.Two f g} (ha : Can α) (hb : Can β) : α = β := by
  obtain ⟨e, rfl⟩ := ha
  obtain ⟨e', rfl⟩ := hb
  rfl

def C₀ : StrictTwoCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  Two := fun _ _ => PUnit
  id1 := fun _ => PUnit.unit
  comp1 := fun _ _ => PUnit.unit
  comp1_assoc := by intros; rfl
  comp1_id_left := by intros; exact Subsingleton.elim _ _
  comp1_id_right := by intros; exact Subsingleton.elim _ _
  id2 := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  vcomp_assoc := by intros; rfl
  vcomp_id_left := by intros; exact Subsingleton.elim _ _
  vcomp_id_right := by intros; exact Subsingleton.elim _ _
  hcomp := fun _ _ => PUnit.unit
  hcomp_id := by intros; rfl
  interchange := by intros; rfl
  hcomp_assoc := by intros; exact Subsingleton.elim _ _
  hcomp_id_left := by intros; exact Subsingleton.elim _ _
  hcomp_id_right := by intros; exact Subsingleton.elim _ _

def point (C : StrictTwoCat) (x : C.Obj) : StrictTwoFunctor C₀ C where
  obj := fun _ => x
  map1 := fun _ => C.id1 x
  map2 := fun _ => C.id2 (C.id1 x)
  map1_id := by intros; rfl
  map1_comp := by intros; exact (C.comp1_id_left (C.id1 x)).symm
  map2_id := by intros; rfl
  map2_vcomp := by intros; exact (C.vcomp_id_left _).symm
  map2_hcomp := by
    intros
    apply can_eq
    · apply can_cast; apply can_id
    · apply can_h <;> apply can_id

theorem point_unique {C : StrictTwoCat} (F : StrictTwoFunctor C₀ C) :
    point C (F.obj PUnit.unit) = F := by
  cases F with
  | mk obj map1 map2 hi hc h2 hv hh =>
    generalize hx : obj PUnit.unit = y
    have eo : obj = fun _ : C₀.Obj => y := by
      funext a; cases a; exact hx
    subst obj
    have em : (fun {a b : C₀.Obj} (_ : C₀.Hom a b) => C.id1 y) = @map1 := by
      funext a b f
      cases a; cases b; cases f
      exact (hi PUnit.unit).symm
    subst map1
    have en : (fun {a b : C₀.Obj} {f g : C₀.Hom a b} (_ : C₀.Two f g) =>
        C.id2 (C.id1 y)) = @map2 := by
      funext a b f g α
      cases a; cases b; cases f; cases g; cases α
      exact (h2 PUnit.unit).symm
    subst map2
    rfl

def pointEquiv (C : StrictTwoCat) : C.Obj ≃ StrictTwoFunctor C₀ C where
  toFun := point C
  invFun := fun F => F.obj PUnit.unit
  left_inv := by intro; rfl
  right_inv := point_unique

def D₀ : StrictTwoCat where
  Obj := PUnit
  Hom := fun _ _ => Bool
  Two := fun f g => PLift (f = g)
  id1 := fun _ => false
  comp1 := fun g f => g || f
  comp1_assoc := by intro a b c d h g f; cases h <;> cases g <;> cases f <;> rfl
  comp1_id_left := by intro a b f; cases f <;> rfl
  comp1_id_right := by intro a b f; cases f <;> rfl
  id2 := fun _ => ⟨rfl⟩
  vcomp := fun β α => ⟨α.down.trans β.down⟩
  vcomp_assoc := by intros; exact Subsingleton.elim _ _
  vcomp_id_left := by intros; exact Subsingleton.elim _ _
  vcomp_id_right := by intros; exact Subsingleton.elim _ _
  hcomp := fun β α => ⟨congrArg₂ (· || ·) β.down α.down⟩
  hcomp_id := by intros; exact Subsingleton.elim _ _
  interchange := by intros; exact Subsingleton.elim _ _
  hcomp_assoc := by intros; exact Subsingleton.elim _ _
  hcomp_id_left := by intros; exact Subsingleton.elim _ _
  hcomp_id_right := by intros; exact Subsingleton.elim _ _

def E₀ : StrictTwoCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  Two := fun _ _ => Bool
  id1 := fun _ => PUnit.unit
  comp1 := fun _ _ => PUnit.unit
  comp1_assoc := by intros; rfl
  comp1_id_left := by intros; exact Subsingleton.elim _ _
  comp1_id_right := by intros; exact Subsingleton.elim _ _
  id2 := fun _ => false
  vcomp := fun β α => β || α
  vcomp_assoc := by intros a b f g h k x y z; cases x <;> cases y <;> cases z <;> rfl
  vcomp_id_left := by intro a b f g x; cases x <;> rfl
  vcomp_id_right := by intro a b f g x; cases x <;> rfl
  hcomp := fun β α => β || α
  hcomp_id := by intros; rfl
  interchange := by
    intro a b c g g' g'' f f' f'' x y z w
    cases x <;> cases y <;> cases z <;> cases w <;> rfl
  hcomp_assoc := by
    intro a b c d h h' g g' f f' x y z
    cases x <;> cases y <;> cases z <;> rfl
  hcomp_id_left := by intro a b f f' x; cases x <;> rfl
  hcomp_id_right := by intro a b f f' x; cases x <;> rfl

def zeroF : StrictTwoFunctor D₀ E₀ where
  obj := fun _ => PUnit.unit
  map1 := fun _ => PUnit.unit
  map2 := fun _ => false
  map1_id := by intros; rfl
  map1_comp := by intros; rfl
  map2_id := by intros; rfl
  map2_vcomp := by intros; rfl
  map2_hcomp := by intros; rfl

def L (v : Bool) : LaxNatTrans (strictToPseudo zeroF) (strictToPseudo zeroF) where
  app := fun _ => PUnit.unit
  nat := fun f => v && f
  nat_two := by
    intro a b f g α
    have e := α.down
    cases e
    cases v <;> cases f <;> rfl
  nat_id := by intro a; cases v <;> rfl
  nat_comp := by intro a b c g f; cases v <;> cases g <;> cases f <;> rfl

theorem tensor : IsLaxGrayTensor C₀ D₀ D₀ := by
  refine ⟨fun E FDE s => s.objEquiv.symm.trans (pointEquiv FDE), ?_⟩
  intro E E' FDE FDE' s s' K P hp H
  apply (pointEquiv FDE').symm.injective
  change s'.objEquiv.symm (compStrictTwoFunctor K H) =
    P.obj (s.objEquiv.symm H)
  apply s'.objEquiv.injective
  rw [Equiv.apply_symm_apply, hp, Equiv.apply_symm_apply]

theorem pseudo_unique {A : StrictTwoCat} (F G : Pseudofunctor A E₀)
    (η θ : PseudoNatTrans F G) : η = θ := by
  have z (ρ : PseudoNatTrans F G) {a b : A.Obj} (f : A.Hom a b) :
      ρ.nat_inv f = false ∧ ρ.nat f = false := by
    have h := ρ.nat_inv_left f
    change (ρ.nat_inv f || ρ.nat f) = false at h
    exact (Bool.or_eq_false_iff.mp h)
  have hn (a b : A.Obj) (f : A.Hom a b) : η.nat f = θ.nat f :=
    (z η f).2.trans (z θ f).2.symm
  have hi (a b : A.Obj) (f : A.Hom a b) : η.nat_inv f = θ.nat_inv f :=
    (z η f).1.trans (z θ f).1.symm
  cases η with
  | mk l i il ir =>
    cases θ with
    | mk m j jl jr =>
      have e : l = m := by
        cases l with
        | mk app nat nt nid nc =>
          cases m with
          | mk app' nat' nt' nid' nc' =>
            have ea : app = app' := by
              funext a
              change (app a : PUnit) = app' a
              exact @Subsingleton.elim PUnit inferInstance (app a) (app' a)
            subst app'
            have en : @nat = @nat' := by
              funext a b f
              exact hn a b f
            subst nat'
            rfl
      subst m
      have ei : @i = @j := by
        funext a b f
        exact hi a b f
      subst j
      rfl

def pointNat {A : StrictTwoCat} {x y : A.Obj} (h : A.Hom x y) :
    PseudoNatTrans (strictToPseudo (point A x)) (strictToPseudo (point A y)) where
  app := fun _ => h
  nat := fun _ => castTwo (A.comp1_id_left h).symm (A.comp1_id_right h).symm (A.id2 h)
  nat_two := by
    intros
    apply can_eq <;>
      repeat first | apply can_v | apply can_h | apply can_cast | apply can_id
  nat_id := by
    intros
    apply can_eq <;>
      repeat first | apply can_v | apply can_h | apply can_cast | apply can_id
  nat_comp := by
    intros
    apply can_eq <;> simp only [strictToPseudo, point] <;>
      repeat' first | apply can_v | apply can_h | apply can_cast | apply can_id
  nat_inv := fun _ => castTwo (A.comp1_id_right h).symm (A.comp1_id_left h).symm (A.id2 h)
  nat_inv_left := by
    intros
    apply can_eq <;>
      repeat first | apply can_v | apply can_h | apply can_cast | apply can_id
  nat_inv_right := by
    intros
    apply can_eq <;>
      repeat first | apply can_v | apply can_h | apply can_cast | apply can_id

def ri {B : StrictTwoCat} {a b : B.Obj} (f : B.Hom a b) : TwoIso B f f :=
  ⟨B.id2 f, B.id2 f, B.vcomp_id_left _, B.vcomp_id_left _⟩

def ei {B : StrictTwoCat} {a b : B.Obj} {f g : B.Hom a b} (e : f = g) :
    TwoIso B f g := by cases e; exact ri f

def si {B : StrictTwoCat} {a b : B.Obj} {f g : B.Hom a b} (e : TwoIso B f g) :
    TwoIso B g f := ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

def ti {B : StrictTwoCat} {a b : B.Obj} {f g h : B.Hom a b}
    (x : TwoIso B f g) (y : TwoIso B g h) : TwoIso B f h where
  hom := B.vcomp y.hom x.hom
  inv := B.vcomp x.inv y.inv
  inv_hom := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc y.inv y.hom x.hom, y.inv_hom,
      B.vcomp_id_left, x.inv_hom]
  hom_inv := by
    rw [B.vcomp_assoc, ← B.vcomp_assoc x.hom x.inv y.inv, x.hom_inv,
      B.vcomp_id_left, y.hom_inv]

def hi {B : StrictTwoCat} {a b c : B.Obj} {f f' : B.Hom a b} {g g' : B.Hom b c}
    (y : TwoIso B g g') (x : TwoIso B f f') :
    TwoIso B (B.comp1 g f) (B.comp1 g' f') where
  hom := B.hcomp y.hom x.hom
  inv := B.hcomp y.inv x.inv
  inv_hom := by rw [← B.interchange, y.inv_hom, x.inv_hom, B.hcomp_id]
  hom_inv := by rw [← B.interchange, y.hom_inv, x.hom_inv, B.hcomp_id]

def collapse {B : StrictTwoCat} {a b : B.Obj} (e : InternalEquiv B a b) (f : B.Hom b b) :
    TwoIso B (B.comp1 (B.comp1 e.toFun (B.comp1 (B.comp1 e.invFun f) e.toFun)) e.invFun) f := by
  let k := hi (hi e.counit (ri f)) e.counit
  refine ti (ei ?_) (ti k (ei ?_))
  · simp only [B.comp1_assoc]
  · rw [B.comp1_id_left, B.comp1_id_right]

theorem allIso {A B : StrictTwoCat} (q : Biequivalence A B)
    (thin : ∀ a b : A.Obj, Subsingleton (A.Hom a b))
    (b : B.Obj) (f g : B.Hom b b) : Nonempty (TwoIso B f g) := by
  obtain ⟨a, ⟨e⟩⟩ := q.ess_surj_obj b
  let f' := B.comp1 (B.comp1 e.invFun f) e.toFun
  let g' := B.comp1 (B.comp1 e.invFun g) e.toFun
  obtain ⟨ff, ⟨ef⟩⟩ := q.ess_surj_hom f'
  obtain ⟨gg, ⟨eg⟩⟩ := q.ess_surj_hom g'
  have eq : ff = gg := (thin a a).elim _ _
  subst gg
  exact ⟨ti (si (collapse e f))
    (ti (hi (hi (ri e.toFun) (ti (si ef) eg)) (ri e.invFun)) (collapse e g))⟩

theorem downIso {A B : StrictTwoCat} (s : PsFunPseudoSpec C₀ A B)
    (all : ∀ b : B.Obj, ∀ f g : B.Hom b b, Nonempty (TwoIso B f g))
    (a : A.Obj) (f g : A.Hom a a) : Nonempty (TwoIso A f g) := by
  obtain ⟨b, hb⟩ := s.objEquiv.surjective (strictToPseudo (point A a))
  have lift : ∀ η θ : PseudoNatTrans (s.objEquiv b) (s.objEquiv b),
      Nonempty (TwoIso A (η.app PUnit.unit) (θ.app PUnit.unit)) := by
    intro η θ
    obtain ⟨f, rfl⟩ := (s.homEquiv b b).surjective η
    obtain ⟨g, rfl⟩ := (s.homEquiv b b).surjective θ
    obtain ⟨e⟩ := all b f g
    refine ⟨⟨(s.twoEquiv f g e.hom).app PUnit.unit,
      (s.twoEquiv g f e.inv).app PUnit.unit, ?_, ?_⟩⟩
    · exact (s.twoEquiv_vcomp e.inv e.hom PUnit.unit).symm.trans
        ((congrArg (fun k => (s.twoEquiv f f k).app PUnit.unit) e.inv_hom).trans
          (s.twoEquiv_id f PUnit.unit))
    · exact (s.twoEquiv_vcomp e.hom e.inv PUnit.unit).symm.trans
        ((congrArg (fun k => (s.twoEquiv g g k).app PUnit.unit) e.hom_inv).trans
          (s.twoEquiv_id g PUnit.unit))
  rw [hb] at lift
  exact lift (pointNat f) (pointNat g)

theorem notAllIso {B : StrictTwoCat} (s : PsFunLaxSpec D₀ E₀ B)
    (all : ∀ b : B.Obj, ∀ f g : B.Hom b b, Nonempty (TwoIso B f g)) : False := by
  obtain ⟨b, hb⟩ := s.objEquiv.surjective (strictToPseudo zeroF)
  have lift : ∀ η θ : LaxNatTrans (s.objEquiv b) (s.objEquiv b),
      ∃ m : Modification η θ, ∃ n : Modification θ η,
        (n.app PUnit.unit || m.app PUnit.unit) = false := by
    intro η θ
    obtain ⟨f, rfl⟩ := (s.homEquiv b b).surjective η
    obtain ⟨g, rfl⟩ := (s.homEquiv b b).surjective θ
    obtain ⟨e⟩ := all b f g
    refine ⟨s.twoEquiv f g e.hom, s.twoEquiv g f e.inv, ?_⟩
    change E₀.vcomp ((s.twoEquiv g f e.inv).app PUnit.unit)
      ((s.twoEquiv f g e.hom).app PUnit.unit) = E₀.id2 _
    exact (s.twoEquiv_vcomp e.inv e.hom PUnit.unit).symm.trans
      ((congrArg (fun k => (s.twoEquiv f f k).app PUnit.unit) e.inv_hom).trans
        (s.twoEquiv_id f PUnit.unit))
  rw [hb] at lift
  obtain ⟨m, n, h⟩ := lift (L false) (L true)
  have hm := (Bool.or_eq_false_iff.mp h).2
  have bad := m.naturality (a := PUnit.unit) (b := PUnit.unit) true
  change ((m.app PUnit.unit || false) || false) = (true || (false || m.app PUnit.unit)) at bad
  rw [hm] at bad
  contradiction

end OMA.P_mo_96611

open OMA.P_mo_96611

theorem OMA.solution : type_of% @OMA.S_mo_96611.main := by
  refine ⟨C₀, D₀, E₀, ⟨D₀, tensor⟩, ?_⟩
  intro T P₁ P₂ P₃ ht s₁ s₂ s₃
  refine ⟨fun q => ?_⟩
  apply notAllIso s₂
  apply downIso s₃
  apply allIso q
  intro a b
  exact ⟨fun f g => (s₁.homEquiv a b).injective (pseudo_unique _ _ _ _)⟩
