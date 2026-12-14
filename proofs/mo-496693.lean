import OMAStatements.S_mo_496693
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

namespace OMA.Mo496693
open OMA.S_mo_496693
universe u

variable {C D : PreaddCat.{u}}
local instance homAdd {X Y : C.Obj} : Add (C.Hom X Y) := ⟨C.add⟩
local instance homNeg {X Y : C.Obj} : Neg (C.Hom X Y) := ⟨C.neg⟩
local instance homZero {X Y : C.Obj} : Zero (C.Hom X Y) := ⟨C.zero X Y⟩

local instance homGroup {X Y : C.Obj} : AddCommGroup (C.Hom X Y) :=
  { AddGroup.ofLeftAxioms C.add_assoc C.zero_add C.neg_add_cancel with
    add_comm := C.add_comm }

private def post {X Y Z : C.Obj} (g : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun f => C.comp f g) (fun f f' => C.add_comp f f' g)

private def pre {X Y Z : C.Obj} (f : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun g => C.comp f g) (fun g g' => C.comp_add f g g')

private theorem zero_comp {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (0 : C.Hom X Y) g = 0 := (post g).map_zero
private theorem comp_zero {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (0 : C.Hom Y Z) = 0 := (pre f).map_zero
private theorem raw_zero_comp {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (C.zero X Y) g = 0 := (post g).map_zero
private theorem raw_comp_zero {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.zero Y Z) = 0 := (pre f).map_zero
private theorem neg_comp {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (-f) g = -(C.comp f g) := (post g).map_neg f
private theorem comp_neg {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (-g) = -(C.comp f g) := (pre f).map_neg g
private theorem add_comp {X Y Z : C.Obj} (f f' : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (f + f') g = C.comp f g + C.comp f' g := C.add_comp f f' g
private theorem comp_add {X Y Z : C.Obj} (f : C.Hom X Y) (g g' : C.Hom Y Z) :
    C.comp f (g + g') = C.comp f g + C.comp f g' := C.comp_add f g g'

private theorem functor_zero (T : AddFunctor C D) (X Y : C.Obj) :
    T.map (C.zero X Y) = D.zero (T.obj X) (T.obj Y) :=
  (AddMonoidHom.mk' (fun f : C.Hom X Y => T.map f) (fun f g => T.map_add f g)).map_zero

private theorem left_eq {A B M T : C.Obj} (b : Biproduct C A B M) (f g : C.Hom M T)
    (hl : C.comp b.inl f = C.comp b.inl g) (hr : C.comp b.inr f = C.comp b.inr g) : f = g := by
  have ht : C.comp b.fst b.inl + C.comp b.snd b.inr = C.id M := b.total
  rw [← C.id_comp f, ← C.id_comp g, ← ht]
  simp only [add_comp, C.comp_assoc, hl, hr]

private theorem split_factor {A B M T : C.Obj} (b : Biproduct C A B M) (f : C.Hom T M)
    (hf : C.comp f b.snd = 0) : C.comp f (C.comp b.fst b.inl) = f := by
  have ht : C.comp b.fst b.inl + C.comp b.snd b.inr = C.id M := b.total
  conv_rhs => rw [← C.comp_id f, ← ht]
  simp only [comp_add, ← C.comp_assoc, hf, zero_comp, add_zero]
private theorem null_eq {P A : CochainComplex C} {f : ChainMap P A}
    (H : ChainHomotopy f (zeroChainMap P A)) {i j k : Int}
    (h : i + 1 = j) (h' : j + 1 = k) :
    (C.comp (H.h h) (A.d h)) + (C.comp (P.d h') (H.h h')) = f.f j := by
  have hh : (C.comp (H.h h) (A.d h)) + (C.comp (P.d h') (H.h h')) =
      f.f j + -(0 : C.Hom (P.obj j) (A.obj j)) := H.homotopy h h'
  simpa only [neg_zero, add_zero] using hh

private def nullHomotopy {P A : CochainComplex C} {f : ChainMap P A}
    (b : ∀ {i j : Int}, i + 1 = j → C.Hom (P.obj j) (A.obj i))
    (hb : ∀ {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k),
      (C.comp (b h) (A.d h)) + (C.comp (P.d h') (b h')) = f.f j) :
    ChainHomotopy f (zeroChainMap P A) where
  h := b
  homotopy {i j k} h h' := by
    change (C.comp (b h) (A.d h)) + (C.comp (P.d h') (b h')) = f.f j + -(0 : C.Hom (P.obj j) (A.obj j))
    rw [neg_zero, add_zero, hb h h']

private theorem lift_cycle {A : CochainComplex C} (ha : IsAcyclic C A)
    {Q : C.Obj} (hq : IsProjective C Q) {i j k : Int}
    (h : i + 1 = j) (h' : j + 1 = k) (r : C.Hom Q (A.obj j))
    (hr : (C.comp r (A.d h')) = 0) : ∃ t : C.Hom Q (A.obj i), (C.comp t (A.d h)) = r := by
  obtain ⟨Z, ι, p, hk, hp, hd⟩ := ha h h'
  obtain ⟨v, hv, _⟩ := hk.2 r hr
  obtain ⟨t, ht⟩ := hq p hp v
  exact ⟨t, by rw [← hd, ← C.comp_assoc, ht, hv]⟩

private theorem filtration_kProjective {P : CochainComplex C} (S : SemiProjFiltration C P) :
    IsKProjective C P := by
  classical
  intro A ha f
  let fS (n : Nat) := compChainMap (S.toP n) f
  let H (n : Nat) := ChainHomotopy (fS n) (zeroChainMap (S.F n) A)
  have fcomm (n : Nat) (i : Int) :
      (C.comp ((S.step n).f i) ((fS (n+1)).f i)) = (fS n).f i := by
    change (C.comp ((S.step n).f i) (C.comp ((S.toP (n+1)).f i) (f.f i))) = _
    rw [← C.comp_assoc, (S.exhaustive i).comm n]
    rfl
  have base : H 0 := by
    apply nullHomotopy (fun {_ _} _ => 0)
    intro i j k h h'
    rw [zero_comp, comp_zero, add_zero]
    rw [← C.id_comp ((fS 0).f j), S.base_zero]
    exact (zero_comp ((fS 0).f j)).symm
  have extend (n : Nat) (old : H n) :
      ∃ next : H (n+1), ∀ {i j : Int} (h : i + 1 = j),
        (C.comp ((S.step n).f j) (next.h h)) = old.h h := by
    let B := S.F (n+1)
    let b := S.split n
    let a : ∀ {i j : Int}, i + 1 = j → C.Hom (B.obj j) (A.obj i) :=
      fun {_ j} h => (C.comp (b j).fst (old.h h))
    have la {i j : Int} (h : i + 1 = j) :
        (C.comp (b j).inl (a h)) = old.h h := by
      change (C.comp (b j).inl (C.comp (b j).fst (old.h h))) = _
      rw [← C.comp_assoc, (b j).inl_fst, C.id_comp]
    have ld {i j : Int} (h : i + 1 = j) :
        (C.comp (b i).inl (B.d h)) = (C.comp ((S.F n).d h) (b j).inl) := by
      simpa only [b, B, S.split_inl] using (S.step n).comm h
    have zd {i j : Int} (h : i + 1 = j) : (C.comp (B.d h) (b j).snd) = 0 := by
      apply left_eq (b i)
      · rw [← C.comp_assoc, ld h, C.comp_assoc, (b j).inl_snd, raw_comp_zero, comp_zero]
      · rw [comp_zero]
        exact S.diff_quot_zero n h
    -- The defect of the extended homotopy factors through the projective complement.
    let r {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :=
      (fS (n+1)).f j + -((C.comp (a h) (A.d h)) + (C.comp (B.d h') (a h')))
    have lr {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
        (C.comp (b j).inl (r h h')) = 0 := by
      dsimp only [r]
      simp only [comp_add, comp_neg, ← C.comp_assoc, la, ld]
      rw [C.comp_assoc ((S.F n).d h'), la, null_eq old h h']
      rw [S.split_inl, fcomm n j, add_neg_cancel]
    have rr {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
        (C.comp (b j).inr (C.comp (r h h') (A.d h'))) = 0 := by
      have h'' : k + 1 = k + 1 := rfl
      have dr : (C.comp (r h h') (A.d h')) = (C.comp (B.d h') (r h' h'')) := by
        dsimp only [r]
        simp only [add_comp, neg_comp, comp_add, comp_neg, C.comp_assoc]
        rw [(fS (n+1)).comm h']
        rw [A.d_comp_d, raw_comp_zero, zero_add]
        rw [← C.comp_assoc (B.d h') (B.d h''), B.d_comp_d, raw_zero_comp, add_zero]
      rw [dr]
      have hd := split_factor (b k) (B.d h') (zd h')
      rw [← hd]
      simp only [C.comp_assoc, lr, comp_zero]
    let hp (i : Int) := (show i + 1 + 1 = (i + 1) + 1 from rfl)
    have lifts (i : Int) :
        ∃ t : C.Hom (S.Q n (i+1)) (A.obj i),
          (C.comp t (A.d (rfl : i+1=i+1))) = (C.comp (b (i+1)).inr (r rfl (hp i))) :=
      lift_cycle ha (S.Q_proj n (i+1)) rfl (hp i) _ (by rw [C.comp_assoc]; exact rr rfl (hp i))
    choose t ht using lifts
    let t' {i j : Int} (h : i + 1 = j) : C.Hom (S.Q n j) (A.obj i) :=
      h ▸ t i
    have ht' {i j k : Int} (h : i + 1 = j) (h' : j + 1 = k) :
        (C.comp (t' h) (A.d h)) = (C.comp (b j).inr (r h h')) := by
      subst j
      subst k
      exact ht i
    let next : H (n+1) := nullHomotopy
      (fun {_ j} h => a h + (C.comp (b j).snd (t' h))) (by
        intro i j k h h'
        change (C.comp (a h + (C.comp (b j).snd (t' h))) (A.d h)) +
          (C.comp (B.d h') (a h' + (C.comp (b k).snd (t' h')))) = _
        have hr : r h h' = (C.comp (b j).snd (C.comp (t' h) (A.d h))) := by
          apply left_eq (b j)
          · rw [lr, ← C.comp_assoc, (b j).inl_snd, raw_zero_comp]
          · rw [← C.comp_assoc, (b j).inr_snd, C.id_comp, ht']
        rw [add_comp, comp_add, ← C.comp_assoc (B.d h') (b k).snd (t' h'), zd, zero_comp, add_zero, C.comp_assoc (b j).snd, ← hr]
        dsimp only [r]
        abel)
    refine ⟨next, ?_⟩
    intro i j h
    change (C.comp ((S.step n).f j) (a h + (C.comp (b j).snd (t' h)))) = _
    rw [← S.split_inl, comp_add, la, ← C.comp_assoc, (b j).inl_snd, raw_zero_comp, add_zero]
  -- Descend the compatible homotopies along the degreewise colimits.
  let allH : (n : Nat) → H n := Nat.rec base (fun n old => Classical.choose (extend n old))
  have compatible (n : Nat) {i j : Int} (h : i + 1 = j) :
      (C.comp ((S.step n).f j) ((allH (n+1)).h h)) = (allH n).h h :=
    Classical.choose_spec (extend n (allH n)) h
  have desc {i j : Int} (h : i + 1 = j) :
      ∃ v : C.Hom (P.obj j) (A.obj i),
        ∀ n, (C.comp ((S.toP n).f j) v) = (allH n).h h :=
    (S.exhaustive j).exists_desc _ (fun n => compatible n h)
  let v {i j : Int} (h : i + 1 = j) := Classical.choose (desc h)
  have hv {i j : Int} (h : i + 1 = j) (n : Nat) :
      (C.comp ((S.toP n).f j) (v h)) = (allH n).h h := Classical.choose_spec (desc h) n
  refine ⟨nullHomotopy (fun {_ _} h => v h) ?_⟩
  intro i j k h h'
  apply (S.exhaustive j).uniq
  intro n
  rw [comp_add, ← C.comp_assoc, hv, ← C.comp_assoc, (S.toP n).comm h', C.comp_assoc, hv]
  exact null_eq (allH n) h h'

private def mapChain (T : AddFunctor C D) {U V : CochainComplex C} (f : ChainMap U V) :
    ChainMap (mapComplex T U) (mapComplex T V) where
  f k := T.map (f.f k)
  comm h := by
    change D.comp (T.map (f.f _)) (T.map (V.d h)) =
      D.comp (T.map (U.d h)) (T.map (f.f _))
    rw [← T.map_comp, ← T.map_comp, f.comm]

private def mapBiprod (T : AddFunctor C D) {U V W : C.Obj} (b : Biproduct C U V W) :
    Biproduct D (T.obj U) (T.obj V) (T.obj W) where
  inl := T.map b.inl
  inr := T.map b.inr
  fst := T.map b.fst
  snd := T.map b.snd
  inl_fst := by rw [← T.map_comp, b.inl_fst, T.map_id]
  inr_snd := by rw [← T.map_comp, b.inr_snd, T.map_id]
  inl_snd := by rw [← T.map_comp, b.inl_snd, functor_zero]
  inr_fst := by rw [← T.map_comp, b.inr_fst, functor_zero]
  total := by rw [← T.map_comp, ← T.map_comp, ← T.map_add, b.total, T.map_id]

private def mapFiltration (T : AddFunctor C D) (hc : PreservesSeqColimits T)
    (hp : ∀ Q : C.Obj, IsProjective C Q → IsProjective D (T.obj Q))
    {P : CochainComplex C} (S : SemiProjFiltration C P) :
    SemiProjFiltration D (mapComplex T P) where
  F n := mapComplex T (S.F n)
  step n := mapChain T (S.step n)
  toP n := mapChain T (S.toP n)
  base_zero k := by
    change D.id (T.obj ((S.F 0).obj k)) = _
    rw [← T.map_id, S.base_zero, functor_zero]
    rfl
  exhaustive k := hc _ _ _ (S.exhaustive k)
  Q n k := T.obj (S.Q n k)
  Q_proj n k := hp _ (S.Q_proj n k)
  split n k := mapBiprod T (S.split n k)
  split_inl n k := congrArg (fun f => T.map f) (S.split_inl n k)
  diff_quot_zero n {i j} h := by
    change D.comp (T.map (S.split n i).inr) (D.comp (T.map ((S.F (n+1)).d h)) (T.map (S.split n j).snd)) = _
    rw [← T.map_comp, ← T.map_comp, S.diff_quot_zero, functor_zero]

private theorem pair_fst {U V W T : C.Obj} (b : Biproduct C U V W)
    (x : C.Hom T U) (y : C.Hom T V) :
    (C.comp ((C.comp x b.inl) + (C.comp y b.inr)) b.fst) = x := by
  rw [add_comp, C.comp_assoc, C.comp_assoc, b.inl_fst, b.inr_fst,
    C.comp_id, raw_comp_zero, add_zero]

private theorem pair_snd {U V W T : C.Obj} (b : Biproduct C U V W)
    (x : C.Hom T U) (y : C.Hom T V) :
    (C.comp ((C.comp x b.inl) + (C.comp y b.inr)) b.snd) = y := by
  rw [add_comp, C.comp_assoc, C.comp_assoc, b.inl_snd, b.inr_snd,
    C.comp_id, raw_comp_zero, zero_add]

private def castB {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a i : Int} (h : a + 1 = i) :
    Biproduct C (X.obj i) (Y.obj a) (M.obj a) :=
  h ▸ m.biprod a

private theorem castB_inr {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a i : Int} (h : a + 1 = i) :
    (castB m h).inr = (m.biprod a).inr := by
  subst i
  rfl

private theorem castB_snd {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a i : Int} (h : a + 1 = i) :
    (castB m h).snd = (m.biprod a).snd := by
  subst i
  rfl

private def sAt {X Y : CochainComplex C} (s : ChainMap X Y)
    {i b : Int} (e : b = i) : C.Hom (X.obj i) (Y.obj b) :=
  e ▸ s.f b

private theorem cone_inl {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) (h' : i + 1 = j) :
    (C.comp (castB m ha).inl (M.d h)) =
      (C.comp (-(X.d h')) (castB m hb).inl) + (C.comp (sAt s (h.symm.trans ha)) (castB m hb).inr) := by
  subst i
  subst b
  subst j
  exact m.d_inl rfl

private theorem cone_inr {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) :
    (C.comp (castB m ha).inr (M.d h)) = (C.comp (Y.d h) (castB m hb).inr) := by
  subst i
  subst b
  subst j
  exact m.d_inr rfl

private theorem cone_fst {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) (h' : i + 1 = j) :
    (C.comp (M.d h) (castB m hb).fst) = (C.comp (castB m ha).fst (-(X.d h'))) := by
  apply left_eq (castB m ha)
  · rw [← C.comp_assoc, cone_inl m ha hb h h', pair_fst, ← C.comp_assoc,
      (castB m ha).inl_fst, C.id_comp]
  · rw [← C.comp_assoc, cone_inr m ha hb h, C.comp_assoc,
      (castB m hb).inr_fst, raw_comp_zero, ← C.comp_assoc,
      (castB m ha).inr_fst, raw_zero_comp]

private theorem cone_snd {X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) {a b i j : Int} (ha : a + 1 = i) (hb : b + 1 = j)
    (h : a + 1 = b) (h' : i + 1 = j) :
    (C.comp (M.d h) (castB m hb).snd) =
      (C.comp (castB m ha).fst (sAt s (h.symm.trans ha))) + (C.comp (castB m ha).snd (Y.d h)) := by
  apply left_eq (castB m ha)
  · rw [← C.comp_assoc, cone_inl m ha hb h h', pair_snd, comp_add,
      ← C.comp_assoc, ← C.comp_assoc, (castB m ha).inl_fst,
      (castB m ha).inl_snd, C.id_comp, raw_zero_comp, add_zero]
  · rw [← C.comp_assoc, cone_inr m ha hb h, C.comp_assoc, (castB m hb).inr_snd,
      C.comp_id, comp_add, ← C.comp_assoc, ← C.comp_assoc,
      (castB m ha).inr_fst, (castB m ha).inr_snd, raw_zero_comp, C.id_comp, zero_add]

private theorem prev_eq (i : Int) : i - 1 + 1 = i := by omega
private theorem prev_step {i j : Int} (h : i + 1 = j) : (i - 1) + 1 = j - 1 := by omega

private abbrev back (M : CochainComplex C) : CochainComplex C where
  obj i := M.obj (i - 1)
  d h := -(M.d (prev_step h))
  d_comp_d {i j k} h h' := by
    rw [neg_comp, comp_neg, neg_neg]
    exact M.d_comp_d (prev_step h) (prev_step h')


private theorem prev_unique {j : Int} {T : Sort*} (F : ∀ i : Int, i + 1 = j → T)
    {a b : Int} (ha : a + 1 = j) (hb : b + 1 = j) : F a ha = F b hb := by
  have e : b = a := by omega
  subst b
  rfl

private theorem cone_surj {P X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) (hp : IsKProjective C P) (hm : IsAcyclic C M)
    (g : ChainMap P Y) :
    ∃ f : ChainMap P X, Nonempty (ChainHomotopy (compChainMap f s) g) := by
  let G : ChainMap P M :=
    { f := fun j => (C.comp (g.f j) (m.biprod j).inr)
      comm := by
        intro i j h
        rw [C.comp_assoc, m.d_inr, ← C.comp_assoc, g.comm, C.comp_assoc] }
  obtain ⟨H⟩ := hp M hm G
  let α {i j : Int} (h : i+1=j) := (C.comp (H.h h) (castB m h).fst)
  let β {i j : Int} (h : i+1=j) := (C.comp (H.h h) (m.biprod i).snd)
  let F (j : Int) := α (prev_eq j)
  have f_eq {i j : Int} (h : i+1=j) : F j = α h :=
    prev_unique (fun _ q => α q) (prev_eq j) h
  have proj_fst {i j k : Int} (h : i+1=j) (h' : j+1=k) :
      -(C.comp (α h) (X.d h')) + (C.comp (P.d h') (α h')) = 0 := by
    have hh := congrArg (fun z => (C.comp z (castB m h').fst)) (null_eq H h h')
    change (C.comp ((C.comp (H.h h) (M.d h)) + (C.comp (P.d h') (H.h h'))) (castB m h').fst) =
      (C.comp (C.comp (g.f j) (m.biprod j).inr) (castB m h').fst) at hh
    rw [← castB_inr m h'] at hh
    simp only [add_comp, C.comp_assoc, cone_fst m h h' h h', (castB m h').inr_fst,
      raw_comp_zero] at hh
    simpa only [α, C.comp_assoc, comp_neg] using hh
  have proj_snd {i j k : Int} (h : i+1=j) (h' : j+1=k) :
      (C.comp (α h) (s.f j)) + (C.comp (β h) (Y.d h)) + (C.comp (P.d h') (β h')) = g.f j := by
    have hh := congrArg (fun z => (C.comp z (castB m h').snd)) (null_eq H h h')
    change (C.comp ((C.comp (H.h h) (M.d h)) + (C.comp (P.d h') (H.h h'))) (castB m h').snd) =
      (C.comp (C.comp (g.f j) (m.biprod j).inr) (castB m h').snd) at hh
    rw [← castB_inr m h'] at hh
    simp only [add_comp, C.comp_assoc, cone_snd m h h' h h', (castB m h').inr_snd,
      C.comp_id, comp_add] at hh
    simpa only [α, β, C.comp_assoc, sAt, castB_snd] using hh
  let f : ChainMap P X :=
    { f := F
      comm := by
        intro j k h'
        rw [f_eq (prev_eq j), f_eq h']
        exact neg_add_eq_zero.mp (proj_fst (prev_eq j) h') }
  refine ⟨f, ⟨{ h := fun h => -β h, homotopy := ?_ }⟩⟩
  intro i j k h h'
  change (C.comp (-β h) (Y.d h)) + (C.comp (P.d h') (-β h')) = (C.comp (F j) (s.f j)) + -(g.f j)
  rw [f_eq h, neg_comp, comp_neg, ← proj_snd h h']
  abel

private theorem cone_inj_snd {P X Y : CochainComplex C} {s : ChainMap X Y}
    {f g : ChainMap P X}
    (H : ChainHomotopy (compChainMap f s) (compChainMap g s))
    {a b i j : Int} (ha : a+1=i) (hb : b+1=j) (h : a+1=b) (h' : i+1=j) :
    (C.comp (f.f i + -(g.f i)) (sAt s (h.symm.trans ha))) + (C.comp (-H.h ha) (Y.d h)) =
      -(C.comp (P.d h') (-H.h hb)) := by
  subst i
  subst b
  subst j
  let q : a+1=a+1 := rfl
  let q' : a+1+1=a+1+1 := rfl
  have hh : (C.comp (H.h q) (Y.d q)) + (C.comp (P.d q') (H.h q')) =
    (C.comp (f.f (a+1)) (s.f (a+1))) + -(C.comp (g.f (a+1)) (s.f (a+1))) := H.homotopy q q'
  change (C.comp (f.f (a+1) + -(g.f (a+1))) (s.f (a+1))) + (C.comp (-H.h q) (Y.d q)) =
    -(C.comp (P.d q') (-H.h q'))
  rw [add_comp, neg_comp, neg_comp, comp_neg, ← hh]
  abel

private theorem cone_inj {P X Y M : CochainComplex C} {s : ChainMap X Y}
    (m : IsMappingCone s M) (hp : IsKProjective C P) (hm : IsAcyclic C M)
    (f g : ChainMap P X)
    (hh : Nonempty (ChainHomotopy (compChainMap f s) (compChainMap g s))) :
    Nonempty (ChainHomotopy f g) := by
  obtain ⟨H⟩ := hh
  have hA : IsAcyclic C (back M) := by
    intro i j k h h'
    obtain ⟨Z, ι, p, hk, he, hd⟩ := hm (prev_step h) (prev_step h')
    refine ⟨Z, ι, -p, ⟨?_, ?_⟩, ?_, ?_⟩
    · change (C.comp ι (-(M.d (prev_step h')))) = 0
      rw [comp_neg, hk.1]
      exact neg_zero
    · intro W g hg
      apply hk.2 g
      change (C.comp g (-(M.d (prev_step h')))) = 0 at hg
      rwa [comp_neg, neg_eq_zero] at hg
    · intro W v w e
      rw [neg_comp, neg_comp, neg_inj] at e
      exact he v w e
    · change (C.comp (-p) ι) = -(M.d (prev_step h))
      rw [neg_comp, hd]
  let B (i : Int) := castB m (prev_eq i)
  let a (i : Int) := f.f i + -(g.f i)
  let b (i : Int) := -H.h (prev_eq i)
  -- The difference and its homotopy in Y give a map to the shifted cone.
  let J : ChainMap P (back M) :=
    { f := fun i => (C.comp (a i) (B i).inl) + (C.comp (b i) (B i).inr)
      comm := by
        intro i j h
        have hx : (C.comp (a i) (-(X.d h))) = -(C.comp (P.d h) (a j)) := by
          simp only [a, comp_neg, add_comp, neg_comp, comp_add, f.comm, g.comm]
        have hy := cone_inj_snd H (prev_eq i) (prev_eq j) (prev_step h) h
        change (C.comp (a i) (sAt s ((prev_step h).symm.trans (prev_eq i)))) +
          (C.comp (b i) (Y.d (prev_step h))) = -(C.comp (P.d h) (b j)) at hy
        have hl := cone_inl m (prev_eq i) (prev_eq j) (prev_step h) h
        have hr := cone_inr m (prev_eq i) (prev_eq j) (prev_step h)
        change (C.comp (B i).inl (M.d (prev_step h))) =
          (C.comp (-(X.d h)) (B j).inl) +
            (C.comp (sAt s ((prev_step h).symm.trans (prev_eq i))) (B j).inr) at hl
        change (C.comp (B i).inr (M.d (prev_step h))) = (C.comp (Y.d (prev_step h)) (B j).inr) at hr
        change (C.comp ((C.comp (a i) (B i).inl) + (C.comp (b i) (B i).inr)) (-(M.d (prev_step h)))) =
          (C.comp (P.d h) ((C.comp (a j) (B j).inl) + (C.comp (b j) (B j).inr)))
        rw [comp_neg, neg_eq_iff_eq_neg]
        simp only [add_comp, C.comp_assoc, hl, hr, comp_add, neg_add]
        simp only [← C.comp_assoc]
        rw [hx, add_assoc, ← add_comp, hy, neg_comp, neg_comp] }
  obtain ⟨K⟩ := hp (back M) hA J
  refine ⟨{ h := fun {i _} h => (C.comp (K.h h) (B i).fst), homotopy := ?_ }⟩
  intro i j k h h'
  have hf := cone_fst m (prev_eq i) (prev_eq j) (prev_step h) h
  change (C.comp (M.d (prev_step h)) (B j).fst) = (C.comp (B i).fst (-(X.d h))) at hf
  have he := congrArg (fun z => (C.comp z (B j).fst)) (null_eq K h h')
  change (C.comp ((C.comp (K.h h) (-(M.d (prev_step h)))) + (C.comp (P.d h') (K.h h'))) (B j).fst) =
    (C.comp ((C.comp (a j) (B j).inl) + (C.comp (b j) (B j).inr)) (B j).fst) at he
  rw [pair_fst, add_comp, comp_neg, neg_comp, C.comp_assoc, hf, C.comp_assoc] at he
  simp only [← C.comp_assoc (K.h h), comp_neg] at he
  change (C.comp (C.comp (K.h h) (B i).fst) (X.d h)) + (C.comp (P.d h') (C.comp (K.h h') (B j).fst)) = a j
  simpa only [neg_neg, C.comp_assoc] using he

end OMA.Mo496693

open OMA.S_mo_496693 OMA.Mo496693

theorem OMA.solution : type_of% @OMA.S_mo_496693.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C P h
    obtain ⟨S⟩ := h
    exact filtration_kProjective S
  · intro C D T hc hp P h
    obtain ⟨S⟩ := h
    let R := mapFiltration T hc hp S
    exact ⟨⟨R⟩, filtration_kProjective R⟩
  · intro C P X Y M s hp hc hm
    obtain ⟨m⟩ := hc
    exact ⟨cone_inj m hp hm, cone_surj m hp hm⟩
