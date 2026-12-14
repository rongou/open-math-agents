import OMAStatements.S_mo_463382
import Mathlib

open OMA.S_mo_463382
open Function
namespace OMA.Mo463382

universe u

scoped instance instG (A : AbGrp.{u}) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ nsmul
  nsmul := nsmul
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl

def pack (G : Type u) [AddCommGroup G] : AbGrp.{u} :=
  ⟨G, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero, add_comm, neg_add_cancel⟩

abbrev H (A B : AbGrp.{u}) := A.Carrier →+ B.Carrier

def lin {A B : AbGrp.{u}} (f : AbHom A B) : H A B :=
  AddMonoidHom.mk' f.toFun f.map_add

def raw {A B : AbGrp.{u}} (f : H A B) : AbHom A B :=
  ⟨f, f.map_add⟩

@[simp] theorem lr {A B : AbGrp.{u}} (f : H A B) : lin (raw f) = f := by ext; rfl
@[simp] theorem rl {A B : AbGrp.{u}} (f : AbHom A B) : raw (lin f) = f := by cases f; rfl

theorem raw_inj {A B : AbGrp.{u}} {f g : H A B} (h : raw f = raw g) : f = g := by
  simpa using congrArg lin h

theorem extRaw {A B : AbGrp.{u}} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  have hh : lin f = lin g := AddMonoidHom.ext h
  simpa using congrArg raw hh

def ap (F : AddFunctor.{u}) {A B : AbGrp.{u}} (f : H A B) : H (F.obj A) (F.obj B) :=
  lin (F.map (raw f))

@[simp] theorem ap_id (F : AddFunctor.{u}) (A : AbGrp.{u}) :
    ap F (AddMonoidHom.id A.Carrier) = AddMonoidHom.id _ :=
  congrArg lin (F.map_id A)

@[simp] theorem ap_comp (F : AddFunctor.{u}) {A B C : AbGrp.{u}} (g : H B C) (f : H A B) :
    ap F (g.comp f) = (ap F g).comp (ap F f) :=
  congrArg lin (F.map_comp (raw g) (raw f))

@[simp] theorem ap_add (F : AddFunctor.{u}) {A B : AbGrp.{u}} (f g : H A B) :
    ap F (f + g) = ap F f + ap F g :=
  congrArg lin (F.map_add (raw f) (raw g))

@[simp] theorem ap_zero (F : AddFunctor.{u}) (A B : AbGrp.{u}) :
    ap F (0 : H A B) = 0 := by
  have h := ap_add F (0 : H A B) 0
  rw [zero_add] at h
  symm
  exact add_left_cancel (show ap F (0 : H A B) + 0 = _ by simpa only [add_zero] using h)

@[simp] theorem ap_neg (F : AddFunctor.{u}) {A B : AbGrp.{u}} (f : H A B) :
    ap F (-f) = -ap F f := by
  have h := ap_add F (-f) f
  rw [neg_add_cancel, ap_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[simp] theorem ap_sub (F : AddFunctor.{u}) {A B : AbGrp.{u}} (f g : H A B) :
    ap F (f - g) = ap F f - ap F g := by simp [sub_eq_add_neg]

theorem ap_surj {F : AddFunctor.{u}} (hF : IsOuterExact F) {A B : AbGrp.{u}}
    {f : H A B} (h : Surjective f) : Surjective (ap F f) := hF.2 (raw f) h

def iso {A B : AbGrp.{u}} (e : A.Carrier ≃+ B.Carrier) : AbIso A B :=
  ⟨raw e.toAddMonoidHom, raw e.symm.toAddMonoidHom, e.left_inv, e.right_inv⟩

abbrev K {A B : AbGrp.{u}} (p : H A B) := pack p.ker

def kin {A B : AbGrp.{u}} (p : H A B) : H (K p) A := p.ker.subtype

def intoK {A B C : AbGrp.{u}} {p : H B C} (f : H A B) (h : p.comp f = 0) : H A (K p) :=
  f.codRestrict p.ker fun x => DFunLike.congr_fun h x

def free (X : AbGrp.{u}) : AbGrp.{u} := pack (FreeAbelianGroup X.Carrier)

def cover (X : AbGrp.{u}) : H (free X) X :=
  FreeAbelianGroup.lift id

theorem cover_surj (X : AbGrp.{u}) : Surjective (cover X) :=
  fun x => ⟨FreeAbelianGroup.of x, FreeAbelianGroup.lift_apply_of _ _⟩

theorem free_proj (X : AbGrp.{u}) : IsProjective (free X) := by
  intro A B p hp f
  let g : H (free X) A := FreeAbelianGroup.lift
    (fun x => Classical.choose (hp (f.toFun (FreeAbelianGroup.of x))))
  refine ⟨raw g, fun x => DFunLike.congr_fun (f := (lin p).comp g) (g := lin f) ?_ x⟩
  apply FreeAbelianGroup.lift_ext
  intro y
  change p.toFun (FreeAbelianGroup.lift _ (FreeAbelianGroup.of y)) = _
  rw [FreeAbelianGroup.lift_apply_of]
  exact Classical.choose_spec (hp (f.toFun (FreeAbelianGroup.of y)))

theorem project_lift {P A B : AbGrp.{u}} (hP : IsProjective P)
    (p : H A B) (hp : Surjective p) (f : H P B) :
    ∃ g : H P A, p.comp g = f := by
  obtain ⟨g, hg⟩ := hP (raw p) hp (raw f)
  exact ⟨lin g, AddMonoidHom.ext hg⟩

def sesOf {A B : AbGrp.{u}} (p : H A B) (hp : Surjective p) : ShortExactSeq :=
  ⟨K p, A, B, raw (kin p), raw p, fun _ _ h => Subtype.ext h, hp,
    fun x => x.property, fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩

abbrev si (s : ShortExactSeq.{u}) := lin s.i
abbrev sp (s : ShortExactSeq.{u}) := lin s.p

theorem sp_si (s : ShortExactSeq.{u}) : (sp s).comp (si s) = 0 :=
  AddMonoidHom.ext s.exact_mid.1

noncomputable def toKer (s : ShortExactSeq.{u}) : s.A.Carrier ≃+ (sp s).ker :=
  AddEquiv.ofBijective (intoK (si s) (sp_si s))
    ⟨fun _ _ h => s.i_inj _ _ (congrArg Subtype.val h),
     fun x => let ⟨a, ha⟩ := s.exact_mid.2 x.val x.property
              ⟨a, Subtype.ext ha⟩⟩

theorem ker_factor (s : ShortExactSeq.{u}) {U : AbGrp.{u}} (g : H U s.B)
    (hg : (sp s).comp g = 0) :
    ∃ a : H U s.A, (si s).comp a = g := by
  refine ⟨(toKer s).symm.toAddMonoidHom.comp (intoK g hg), AddMonoidHom.ext ?_⟩
  intro x
  exact congrArg Subtype.val ((toKer s).apply_symm_apply (intoK g hg x))

abbrev R (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) := (ap F (si s)).range

abbrev Q (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) :=
  pack ((F.obj s.B).Carrier ⧸ R F s)

def mkQ (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) : H (F.obj s.B) (Q F s) :=
  QuotientAddGroup.mk' _

theorem mkQ_surj (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) :
    Surjective (mkQ F s) := QuotientAddGroup.mk'_surjective _

theorem mkQ_zero (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) (x : (F.obj s.B).Carrier) :
    mkQ F s x = 0 ↔ x ∈ R F s := QuotientAddGroup.eq_zero_iff x

theorem checkQ {F : AddFunctor.{u}} {s : ShortExactSeq.{u}} {B : AbGrp.{u}}
    {f g : H (Q F s) B} (h : ∀ x, f (mkQ F s x) = g (mkQ F s x)) : f = g := by
  ext x
  obtain ⟨y, rfl⟩ := mkQ_surj F s x
  exact h y

def outQ {F : AddFunctor.{u}} {s : ShortExactSeq.{u}} {B : AbGrp.{u}}
    (f : H (F.obj s.B) B) (h : f.comp (ap F (si s)) = 0) : H (Q F s) B :=
  QuotientAddGroup.lift _ f (fun _ ⟨x, hx⟩ => hx ▸ DFunLike.congr_fun h x)

@[simp] theorem outQ_mk {F : AddFunctor.{u}} {s : ShortExactSeq.{u}} {B : AbGrp.{u}}
    (f : H (F.obj s.B) B) (h : f.comp (ap F (si s)) = 0) (x : (F.obj s.B).Carrier) :
    outQ f h (mkQ F s x) = f x := rfl

theorem ap_sp_si (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) :
    (ap F (sp s)).comp (ap F (si s)) = 0 := by
  rw [← ap_comp, sp_si, ap_zero]

def eps (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) : H (Q F s) (F.obj s.C) :=
  outQ (ap F (sp s)) (ap_sp_si F s)

@[simp] theorem eps_mk (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) (x : (F.obj s.B).Carrier) :
    eps F s (mkQ F s x) = ap F (sp s) x := rfl

theorem eps_surj {F : AddFunctor.{u}} (hF : IsOuterExact F) (s : ShortExactSeq.{u}) :
    Surjective (eps F s) := by
  intro y
  obtain ⟨x, hx⟩ := ap_surj hF (f := sp s) s.p_surj y
  exact ⟨mkQ F s x, hx⟩

def move (F : AddFunctor.{u}) {s t : ShortExactSeq.{u}}
    (f : H s.C t.C) (g : H s.B t.B) (hg : (sp t).comp g = f.comp (sp s)) :
    H (Q F s) (Q F t) :=
  outQ ((mkQ F t).comp (ap F g)) (by
    obtain ⟨a, ha⟩ := ker_factor t (g.comp (si s)) (by
      rw [← AddMonoidHom.comp_assoc, hg, AddMonoidHom.comp_assoc, sp_si]
      simp)
    ext x
    change mkQ F t (ap F g (ap F (si s) x)) = 0
    apply (mkQ_zero F t _).2
    refine ⟨ap F a x, ?_⟩
    have h := congrArg (ap F) ha
    simpa only [ap_comp, AddMonoidHom.comp_apply] using DFunLike.congr_fun h x)

@[simp] theorem move_mk (F : AddFunctor.{u}) {s t : ShortExactSeq.{u}}
    (f : H s.C t.C) (g : H s.B t.B) (hg : (sp t).comp g = f.comp (sp s))
    (x : (F.obj s.B).Carrier) :
    move F f g hg (mkQ F s x) = mkQ F t (ap F g x) := rfl

theorem move_indep (F : AddFunctor.{u}) {s t : ShortExactSeq.{u}}
    (f : H s.C t.C) (g₁ g₂ : H s.B t.B)
    (h₁ : (sp t).comp g₁ = f.comp (sp s)) (h₂ : (sp t).comp g₂ = f.comp (sp s)) :
    move F f g₁ h₁ = move F f g₂ h₂ := by
  obtain ⟨a, ha⟩ := ker_factor t (g₁ - g₂) (by
    ext x
    change sp t (g₁ x - g₂ x) = 0
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (h₁.trans h₂.symm) x)
  apply checkQ
  intro x
  simp only [move_mk]
  apply sub_eq_zero.mp
  rw [← map_sub, mkQ_zero]
  refine ⟨ap F a x, ?_⟩
  have h := congrArg (ap F) ha
  simpa only [ap_comp, ap_sub, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply] using DFunLike.congr_fun h x

theorem eps_move (F : AddFunctor.{u}) {s t : ShortExactSeq.{u}}
    (f : H s.C t.C) (g : H s.B t.B) (hg : (sp t).comp g = f.comp (sp s)) :
    (eps F t).comp (move F f g hg) = (ap F f).comp (eps F s) := by
  apply checkQ
  intro x
  have h := congrArg (ap F) hg
  simpa only [AddMonoidHom.comp_apply, move_mk, eps_mk, ap_comp] using DFunLike.congr_fun h x

theorem move_id (F : AddFunctor.{u}) (s : ShortExactSeq.{u})
    (g : H s.B s.B) (hg : (sp s).comp g = (AddMonoidHom.id _).comp (sp s)) :
    move F (AddMonoidHom.id _) g hg = AddMonoidHom.id _ := by
  rw [move_indep F _ g (AddMonoidHom.id _) hg (by simp)]
  apply checkQ
  intro x
  simp

theorem move_comp (F : AddFunctor.{u}) {s t v : ShortExactSeq.{u}}
    (f : H s.C t.C) (h : H t.C v.C) (g : H s.B t.B) (j : H t.B v.B)
    (hg : (sp t).comp g = f.comp (sp s)) (hj : (sp v).comp j = h.comp (sp t)) :
    move F (h.comp f) (j.comp g) (by rw [← AddMonoidHom.comp_assoc, hj,
      AddMonoidHom.comp_assoc, hg, AddMonoidHom.comp_assoc]) =
      (move F h j hj).comp (move F f g hg) := by
  apply checkQ
  intro x
  simp

theorem move_add (F : AddFunctor.{u}) {s t : ShortExactSeq.{u}}
    (f h : H s.C t.C) (g j : H s.B t.B)
    (hg : (sp t).comp g = f.comp (sp s)) (hj : (sp t).comp j = h.comp (sp s)) :
    move F (f + h) (g + j) (by
      ext x
      change sp t (g x + j x) = f (sp s x) + h (sp s x)
      rw [map_add]
      exact congrArg₂ (· + ·) (DFunLike.congr_fun hg x) (DFunLike.congr_fun hj x)) =
      move F f g hg + move F h j hj := by
  apply checkQ
  intro x
  simp

def pres (X : AbGrp.{u}) := sesOf (cover X) (cover_surj X)

noncomputable def liftPres {X Y : AbGrp.{u}} (f : H X Y) : H (pres X).B (pres Y).B :=
  Classical.choose (project_lift (free_proj X) (sp (pres Y)) (cover_surj Y)
    (f.comp (sp (pres X))))

theorem liftPres_spec {X Y : AbGrp.{u}} (f : H X Y) :
    (sp (pres Y)).comp (liftPres f) = f.comp (sp (pres X)) :=
  Classical.choose_spec (project_lift (free_proj X) (sp (pres Y)) (cover_surj Y)
    (f.comp (sp (pres X))))

noncomputable def lowMap (F : AddFunctor.{u}) {X Y : AbGrp.{u}} (f : H X Y) :
    H (Q F (pres X)) (Q F (pres Y)) :=
  move F f (liftPres f) (liftPres_spec f)

theorem low_id (F : AddFunctor.{u}) (X : AbGrp.{u}) :
    lowMap F (AddMonoidHom.id X.Carrier) = AddMonoidHom.id _ :=
  move_id F (pres X) _ (liftPres_spec _)

theorem low_comp (F : AddFunctor.{u}) {A B C : AbGrp.{u}} (g : H B C) (f : H A B) :
    lowMap F (g.comp f) = (lowMap F g).comp (lowMap F f) :=
  (move_indep F (s := pres A) (t := pres C) (g.comp f) (liftPres (g.comp f))
    ((liftPres g).comp (liftPres f)) (liftPres_spec _) (by
      ext x
      exact (DFunLike.congr_fun (liftPres_spec g) (liftPres f x)).trans
        (congrArg g (DFunLike.congr_fun (liftPres_spec f) x)))).trans
    (move_comp F (s := pres A) (t := pres B) (v := pres C) f g _ _
      (liftPres_spec f) (liftPres_spec g))

theorem low_add (F : AddFunctor.{u}) {A B : AbGrp.{u}} (f g : H A B) :
    lowMap F (f + g) = lowMap F f + lowMap F g :=
  (move_indep F (s := pres A) (t := pres B) (f + g) (liftPres (f + g))
    (liftPres f + liftPres g) (liftPres_spec _) _).trans
    (move_add F (s := pres A) (t := pres B) f g _ _ (liftPres_spec f) (liftPres_spec g))

noncomputable def low (F : AddFunctor.{u}) : AddFunctor.{u} where
  obj X := Q F (pres X)
  map f := raw (lowMap F (lin f))
  map_id X := congrArg raw (low_id F X)
  map_comp g f := congrArg raw (low_comp F (lin g) (lin f))
  map_add f g := congrArg raw (low_add F (lin f) (lin g))

def kerMap {A B C D : AbGrp.{u}} {p : H A B} {q : H C D}
    (f : H A C) (g : H B D) (h : q.comp f = g.comp p) : H (K p) (K q) :=
  intoK (f.comp (kin p)) (AddMonoidHom.ext fun x => by
    change q (f x.val) = 0
    exact (DFunLike.congr_fun h x.val).trans (by change g (p x.val) = 0; rw [x.property, map_zero]))

noncomputable def defect (F : AddFunctor.{u}) : AddFunctor.{u} where
  obj X := K (eps F (pres X))
  map f := raw (kerMap _ _ (eps_move F (lin f) _ (liftPres_spec (lin f))))
  map_id X := by
    apply extRaw
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (low_id F X) x.val
  map_comp g f := by
    apply extRaw
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (low_comp F (lin g) (lin f)) x.val
  map_add f g := by
    apply extRaw
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (low_add F (lin f) (lin g)) x.val

theorem compare (F : AddFunctor.{u}) (t : ShortExactSeq.{u})
    (ht : IsProjective t.B) :
    Nonempty ((K (eps F (pres t.C))).Carrier ≃+ (K (eps F t)).Carrier) := by
  let s := pres t.C
  have hs : IsProjective s.B := free_proj t.C
  let f : H s.C t.C := AddMonoidHom.id _
  let f' : H t.C s.C := AddMonoidHom.id _
  obtain ⟨g, hg⟩ := project_lift hs (sp t) t.p_surj (f.comp (sp s))
  obtain ⟨j, hj⟩ := project_lift ht (sp s) s.p_surj (f'.comp (sp t))
  let a := kerMap (move F f g hg) (ap F f) (eps_move F f g hg)
  let b := kerMap (move F f' j hj) (ap F f') (eps_move F f' j hj)
  have hleft : LeftInverse b a := by
    intro x
    apply Subtype.ext
    change ((move F f' j hj).comp (move F f g hg)) x.val = x.val
    rw [← move_comp]
    exact DFunLike.congr_fun (move_id F s _ _) x.val
  have hright : RightInverse b a := by
    intro x
    apply Subtype.ext
    change ((move F f g hg).comp (move F f' j hj)) x.val = x.val
    rw [← move_comp]
    exact DFunLike.congr_fun (move_id F t _ _) x.val
  exact ⟨AddEquiv.ofBijective a ⟨hleft.injective, hright.surjective⟩⟩

def midMap (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) :
    H (MiddleHomology F s) (K (eps F s)) where
  toFun := Quot.lift (fun x => ⟨mkQ F s x.val, x.property⟩) (by
    intro x y ⟨a, ha⟩
    apply Subtype.ext
    change mkQ F s x.val = mkQ F s y.val
    apply sub_eq_zero.mp
    rw [← map_sub, mkQ_zero]
    exact ⟨a, ha.symm⟩)
  map_zero' := Subtype.ext (map_zero (mkQ F s))
  map_add' := by
    intro x y
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    exact Subtype.ext (map_add (mkQ F s) x.val y.val)

theorem midBij (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) : Bijective (midMap F s) := by
  constructor
  · intro x y h
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    have h' : mkQ F s x.val = mkQ F s y.val := congrArg Subtype.val h
    have hz : mkQ F s (x.val - y.val) = 0 := by rw [map_sub, h', sub_self]
    obtain ⟨a, ha⟩ := (mkQ_zero F s _).1 hz
    exact Quot.sound ⟨a, ha.symm⟩
  · intro x
    obtain ⟨y, hy⟩ := mkQ_surj F s x.val
    have h : ap F (sp s) y = 0 := by rw [← eps_mk, hy]; exact x.property
    exact ⟨Quot.mk _ ⟨y, h⟩, Subtype.ext hy⟩

theorem zero_iff (F : AddFunctor.{u}) (s : ShortExactSeq.{u}) :
    IsZeroAb (K (eps F s)) ↔ IsExactAt (F.map s.i) (F.map s.p) := by
  constructor
  · intro hz
    refine ⟨DFunLike.congr_fun (ap_sp_si F s), fun x hx => ?_⟩
    exact (mkQ_zero F s x).1 (congrArg Subtype.val (hz ⟨mkQ F s x, hx⟩))
  · intro he x
    obtain ⟨y, hy⟩ := mkQ_surj F s x.val
    have hh : ap F (sp s) y = 0 := by rw [← eps_mk, hy]; exact x.property
    apply Subtype.ext
    exact hy.symm.trans ((mkQ_zero F s y).2 (he.2 y hh))

theorem exact_at_proj (F : AddFunctor.{u}) (s : ShortExactSeq.{u})
    (hC : IsProjective s.C) : IsExactAt (F.map s.i) (F.map s.p) := by
  obtain ⟨r, hr⟩ := project_lift hC (sp s) s.p_surj (AddMonoidHom.id _)
  let d : H s.B s.B := AddMonoidHom.id _ - r.comp (sp s)
  obtain ⟨a, ha⟩ := ker_factor s d (by
    ext x
    change sp s (x - r (sp s x)) = 0
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hr (sp s x)).symm)
  refine ⟨DFunLike.congr_fun (ap_sp_si F s), fun x hx => ⟨ap F a x, ?_⟩⟩
  have hh := DFunLike.congr_fun (congrArg (ap F) ha) x
  change ap F (sp s) x = 0 at hx
  change ap F (si s) (ap F a x) = x
  simpa [d, hx] using hh

theorem exact_iff_defect (F : AddFunctor.{u}) (hF : IsOuterExact F) :
    IsExact F ↔ ∀ X, IsZeroAb ((defect F).obj X) := by
  constructor
  · intro h X
    exact (zero_iff F (pres X)).2 (h (pres X)).2.2
  · intro h s
    let p : H (free s.B) s.C := (sp s).comp (cover s.B)
    let t := sesOf p ((show Surjective (sp s) from s.p_surj).comp (cover_surj s.B))
    obtain ⟨e⟩ := compare F t (free_proj s.B)
    have ht : IsZeroAb (K (eps F t)) := by
      intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [h s.C y]
      exact e.map_zero
    have he := (zero_iff F t).1 ht
    obtain ⟨a, ha⟩ := ker_factor s ((cover s.B).comp (si t)) (by
      ext x
      exact x.property)
    refine ⟨hF.1 s.i s.i_inj, hF.2 s.p s.p_surj,
      DFunLike.congr_fun (ap_sp_si F s), fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := ap_surj hF (cover_surj s.B) x
    have hz : ap F (sp t) y = 0 := by
      change ap F p y = 0
      rw [show p = (sp s).comp (cover s.B) from rfl, ap_comp, AddMonoidHom.comp_apply, hy]
      exact hx
    obtain ⟨z, hz'⟩ := he.2 y hz
    refine ⟨ap F a z, ?_⟩
    have hh := DFunLike.congr_fun (congrArg (ap F) ha) z
    simp only [ap_comp, AddMonoidHom.comp_apply] at hh
    change ap F (si t) z = y at hz'
    refine hh.trans ?_
    change ap F ((cover s.B).comp (kin p)) z = x
    change ap F (kin p) z = y at hz'
    rw [ap_comp]
    change ap F (cover s.B) (ap F (kin p) z) = x
    exact (congrArg (ap F (cover s.B)) hz').trans hy

def trivial : AddFunctor.{u} where
  obj _ := pack PUnit.{u+1}
  map _ := AbHom.id _
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := extRaw (fun _ => PUnit.ext _ _)

theorem trivial_zero (X : AbGrp.{u}) : IsZeroAb (trivial.obj X) :=
  fun _ => PUnit.ext _ _

noncomputable def general (F : AddFunctor.{u}) (hF : IsOuterExact F) : OuterDerivedData F where
  L
    | 0 => low F
    | _ + 1 => trivial
  I₁ := defect F
  ε X := raw (eps F (pres X))
  ι X := raw (kin (eps F (pres X)))
  ε_nat {X Y} f := (congrArg raw (eps_move F (s := pres X) (t := pres Y)
    (lin f) _ (liftPres_spec (lin f)))).symm
  ι_nat _ := extRaw (fun _ => rfl)
  ι_inj _ := fun _ _ h => Subtype.ext h
  ε_surj X := eps_surj hF (pres X)
  exact_seq _ := ⟨fun x => x.property, fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  mid_hom_iso s hs := by
    obtain ⟨e⟩ := compare F s hs
    exact ⟨iso (e.trans (AddEquiv.ofBijective (midMap F s) (midBij F s)).symm)⟩
  vanish_proj_I₁ X hX := (zero_iff F (pres X)).2 (exact_at_proj F (pres X) hX)
  vanish_proj_L _ X _ := trivial_zero X
  exact_iff := exact_iff_defect F hF
  exact_higher_zero _ _ X := trivial_zero X

theorem mul_outer (n : Nat) : IsOuterExact (mulImageFunctor.{u} n) := by
  constructor
  · intro A B f hf x y h
    apply Subtype.ext
    exact hf _ _ (congrArg Subtype.val h)
  · intro A B f hf y
    obtain ⟨b, hb⟩ := y.property
    obtain ⟨a, ha⟩ := hf b
    refine ⟨⟨nsmul n a, a, rfl⟩, Subtype.ext ?_⟩
    change f.toFun (nsmul n a) = y.val
    change lin f (n • a) = y.val
    rw [map_nsmul]
    exact (congrArg (nsmul n) ha).trans hb

def mulH (n : Nat) (X : AbGrp.{u}) : H X (mulImageGrp n X) :=
  AddMonoidHom.mk' (fun x => ⟨nsmul n x, x, rfl⟩) (fun x y =>
    Subtype.ext (nsmul_add x y n))

theorem mulH_surj (n : Nat) (X : AbGrp.{u}) : Surjective (mulH n X) :=
  fun x => let ⟨y, hy⟩ := x.property
           ⟨y, Subtype.ext hy⟩

theorem mul_natural (n : Nat) {X Y : AbGrp.{u}} (f : H X Y) (x : X.Carrier) :
    ap (mulImageFunctor n) f (mulH n X x) = mulH n Y (f x) :=
  Subtype.ext (map_nsmul f n x)

theorem free_mul_inj (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) :
    Injective (mulH n (free X)) := by
  intro x y h
  have hh : n • (x : FreeAbelianGroup X.Carrier) = n • y := congrArg Subtype.val h
  let e := FreeAbelianGroup.equivFinsupp (X := X.Carrier)
  apply e.injective
  apply Finsupp.ext
  intro i
  have he : n • e x = n • e y := (map_nsmul e.toAddMonoidHom n x).symm.trans
    ((congrArg e hh).trans (map_nsmul e.toAddMonoidHom n y))
  have hi := congrArg (fun q : X.Carrier →₀ ℤ => q i) he
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) hi

noncomputable def freeMul (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) :
    (free X).Carrier ≃+ (mulImageGrp n (free X)).Carrier :=
  AddEquiv.ofBijective (mulH n (free X)) ⟨free_mul_inj n hn X, mulH_surj n _⟩

theorem freeMul_apply (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) (x : (free X).Carrier) :
    freeMul n hn X x = mulH n (free X) x := rfl

noncomputable def rootCover (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) :
    H (mulImageGrp n (free X)) X :=
  (cover X).comp (freeMul n hn X).symm.toAddMonoidHom

theorem rootCover_apply (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) (x : (free X).Carrier) :
    rootCover n hn X (mulH n (free X) x) = cover X x :=
  congrArg (cover X) ((freeMul n hn X).symm_apply_apply x)

theorem rootCover_ker (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u})
    (y : (mulImageGrp n (free X)).Carrier) :
    rootCover n hn X y = 0 ↔ y ∈ R (mulImageFunctor n) (pres X) := by
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := mulH_surj n (free X) y
    rw [rootCover_apply] at hy
    let a : (K (cover X)).Carrier := ⟨x, hy⟩
    refine ⟨mulH n (K (cover X)) a, ?_⟩
    exact mul_natural n (kin (cover X)) a
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := mulH_surj n (K (cover X)) a
    change rootCover n hn X (ap (mulImageFunctor n) (kin (cover X))
      (mulH n (K (cover X)) x)) = 0
    rw [mul_natural, rootCover_apply]
    exact x.property

noncomputable def toX (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) :
    H (Q (mulImageFunctor n) (pres X)) X :=
  outQ (rootCover n hn X) (AddMonoidHom.ext fun x =>
    (rootCover_ker n hn X _).2 ⟨x, rfl⟩)

theorem toX_bij (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) : Bijective (toX n hn X) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨y, rfl⟩ := mkQ_surj (mulImageFunctor n) (pres X) x
    exact (mkQ_zero _ _ _).2 ((rootCover_ker n hn X y).1 hx)
  · intro x
    obtain ⟨y, rfl⟩ := cover_surj X x
    refine ⟨mkQ (mulImageFunctor n) (pres X) (mulH n (free X) y), ?_⟩
    exact rootCover_apply n hn X y

theorem mul_toX (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) :
    (mulH n X).comp (toX n hn X) = eps (mulImageFunctor n) (pres X) := by
    apply checkQ
    intro x
    obtain ⟨y, rfl⟩ := mulH_surj n (free X) x
    change mulH n X (rootCover n hn X (mulH n (free X) y)) =
      ap (mulImageFunctor n) (cover X) (mulH n (free X) y)
    rw [rootCover_apply, mul_natural]

noncomputable def torsionEquiv (n : Nat) (hn : 1 ≤ n) (X : AbGrp.{u}) :
    ((defect (mulImageFunctor n)).obj X).Carrier ≃+ (torsionSubgrp n X).Carrier := by
  let f := toX n hn X
  have h (x : (Q (mulImageFunctor n) (pres X)).Carrier) :
      mulH n X (f x) = eps (mulImageFunctor n) (pres X) x :=
    DFunLike.congr_fun (mul_toX n hn X) x
  let g : H ((defect (mulImageFunctor n)).obj X) (torsionSubgrp n X) :=
    AddMonoidHom.mk' (fun x => ⟨f x.val, congrArg Subtype.val ((h x.val).trans x.property)⟩)
      (fun x y => Subtype.ext (map_add f x.val y.val))
  apply AddEquiv.ofBijective g
  constructor
  · intro x y hxy
    exact Subtype.ext ((toX_bij n hn X).1 (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨x, hx⟩ := (toX_bij n hn X).2 y.val
    have hz : eps (mulImageFunctor n) (pres X) x = 0 := by
      rw [← h, hx]
      exact Subtype.ext y.property
    exact ⟨⟨x, hz⟩, Subtype.ext hx⟩

theorem cyclic_smul (n : Nat) (hn : 1 ≤ n) (m : Nat) (x : (zmodAbGrp.{u} n hn).Carrier) :
    (nsmul m x).down.val = (m * x.down.val) % n := by
  induction m with
  | zero => simp [nsmul, zmodAbGrp]
  | succ m ih =>
    change (((nsmul m x).down.val + x.down.val) % n) = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem cyclic_nonzero (n : Nat) (hn : 1 ≤ n) (h : 2 ≤ n) :
    ¬ IsZeroAb (torsionSubgrp n (zmodAbGrp.{u} n hn)) := by
  intro hz
  let x : (zmodAbGrp.{u} n hn).Carrier := ⟨⟨1, by omega⟩⟩
  have hx : nsmul n x = (zmodAbGrp n hn).zero := by
    apply ULift.ext
    apply Fin.ext
    rw [cyclic_smul]
    change (n * 1) % n = 0
    simp
  have hh := congrArg (fun y : (torsionSubgrp n (zmodAbGrp.{u} n hn)).Carrier =>
    y.val.down.val) (hz ⟨x, hx⟩)
  exact Nat.one_ne_zero hh

end OMA.Mo463382

open OMA.Mo463382
open scoped OMA.Mo463382

theorem OMA.solution : type_of% @OMA.S_mo_463382.main := by
  constructor
  · intro F hF
    exact ⟨general F hF⟩
  · intro n hn
    let D := general (mulImageFunctor n) (mul_outer n)
    refine ⟨mul_outer n, D, ?_, ?_, ?_, ?_⟩
    · intro X
      change Nonempty (AbIso (Q (mulImageFunctor n) (pres X)) X)
      exact ⟨iso (AddEquiv.ofBijective (toX n hn X) (toX_bij n hn X))⟩
    · intro X
      exact ⟨iso (torsionEquiv n hn X)⟩
    · intro k X
      exact trivial_zero X
    · intro h
      have hz : ¬ IsZeroAb (D.I₁.obj (zmodAbGrp n hn)) := by
        intro hz'
        apply cyclic_nonzero n hn h
        intro y
        let e := torsionEquiv n hn (zmodAbGrp n hn)
        obtain ⟨x, hx⟩ := e.surjective y
        exact hx.symm.trans ((congrArg e (hz' x)).trans e.map_zero)
      exact ⟨hz, fun he => hz ((D.exact_iff.1 he) _)⟩
