import OMAStatements.S_mo_362283
import Mathlib.Tactic.Choose

namespace OMA.Mo362283
open OMA.S_mo_362283

variable {C : PreAbelianCat}

@[local simp] private theorem id_comp {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.id Y) f = f := C.id_comp f

@[local simp] private theorem comp_id {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.id X) = f := C.comp_id f

@[local simp] private theorem comp_zero {X Y Z : C.Obj} (f : C.Hom Y Z) :
    C.comp f (C.zero : C.Hom X Y) = C.zero := C.comp_zero f

@[local simp] private theorem zero_comp {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.zero : C.Hom Y Z) f = C.zero := C.zero_comp f

@[local simp] private theorem zero_add {X Y : C.Obj} (f : C.Hom X Y) :
    C.add C.zero f = f := C.zero_add f

@[local simp] private theorem fst_inl (X Y : C.Obj) :
    C.comp (C.fst (X := X) (Y := Y)) C.inl = C.id X := C.fst_inl

@[local simp] private theorem fst_inr (X Y : C.Obj) :
    C.comp (C.fst (X := X) (Y := Y)) C.inr = C.zero := C.fst_inr

@[local simp] private theorem snd_inl (X Y : C.Obj) :
    C.comp (C.snd (X := X) (Y := Y)) C.inl = C.zero := C.snd_inl

@[local simp] private theorem snd_inr (X Y : C.Obj) :
    C.comp (C.snd (X := X) (Y := Y)) C.inr = C.id Y := C.snd_inr

@[local simp] private theorem add_zero {X Y : C.Obj} (f : C.Hom X Y) : C.add f C.zero = f := by
  rw [C.add_comm, C.zero_add]


private theorem cancel_left {X Y : C.Obj} {a b d : C.Hom X Y}
    (h : C.add a b = C.add a d) : b = d := by
  have ha : C.add (C.neg a) a = C.zero := (C.add_comm _ _).trans (C.add_neg a)
  have := congrArg (fun t => C.add (C.neg a) t) h
  simpa only [← C.add_assoc, ha, C.zero_add] using this

private theorem zero_of_zero_obj {X Y : C.Obj} (h : IsZeroObj C X)
    (f : C.Hom X Y) : f = C.zero := by
  rw [← C.comp_id f, h, C.comp_zero]

private theorem zero_to_zero_obj {X Y : C.Obj} (h : IsZeroObj C Y)
    (f : C.Hom X Y) : f = C.zero := by
  rw [← C.id_comp f, h, C.zero_comp]

private theorem map_zero (F : EndoFunctor C) (h : IsReduced F) (X Y : C.Obj) :
    F.map (C.zero : C.Hom X Y) = C.zero := by
  have e : C.comp (C.zero : C.Hom C.zeroObj Y) (C.zero : C.Hom X C.zeroObj) = C.zero :=
    C.comp_zero _
  rw [← e, F.map_comp, zero_of_zero_obj h (F.map (C.zero : C.Hom C.zeroObj Y)), C.zero_comp]

@[local simp] private theorem fst_pair {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp C.fst (prodLift C f g) = f := by
  simp [prodLift, C.comp_add, ← C.comp_assoc]

@[local simp] private theorem snd_pair {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp C.snd (prodLift C f g) = g := by
  simp [prodLift, C.comp_add, ← C.comp_assoc]


private theorem pair_comp {X Y Z W : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (u : C.Hom W Z) :
    C.comp (prodLift C f g) u = prodLift C (C.comp f u) (C.comp g u) := by
  simp only [prodLift, C.add_comp, C.comp_assoc]

private theorem pair_zero (X Y Z : C.Obj) :
    prodLift C (C.zero : C.Hom Z X) (C.zero : C.Hom Z Y) = C.zero := by
  simp [prodLift]

private theorem biprod_ext {X Y Z : C.Obj} {f g : C.Hom Z (C.biprod X Y)}
    (h₁ : C.comp C.fst f = C.comp C.fst g) (h₂ : C.comp C.snd f = C.comp C.snd g) : f = g := by
  simpa only [prodLift, ← C.comp_assoc, ← C.add_comp, C.biprod_id, C.id_comp]
    using congrArg₂ (prodLift C) h₁ h₂

private theorem epi_of_coker {A B Q : C.Obj} {u : C.Hom A B} {q : C.Hom B Q}
    (hq : IsCoker C u q) {Z : C.Obj} {f g : C.Hom Q Z}
    (h : C.comp f q = C.comp g q) : f = g := by
  obtain ⟨_w, _, hw⟩ := hq.2 (C.comp g q) (by simp [C.comp_assoc, hq.1])
  exact (hw f h).trans (hw g rfl).symm

private theorem epi_of_coeq {A B Q : C.Obj} {d e : C.Hom A B} {q : C.Hom B Q}
    (hq : IsCoequalizer C d e q) {Z : C.Obj} {f g : C.Hom Q Z}
    (h : C.comp f q = C.comp g q) : f = g := by
  obtain ⟨w, _, hw⟩ := hq.2 (C.comp g q) (by simp only [C.comp_assoc, hq.1])
  exact (hw f h).trans (hw g rfl).symm

private theorem chosen_coker {A B : C.Obj} (u : C.Hom A B) :
    IsCoker C u (C.cokerMap u) :=
  ⟨C.cokerMap_comp u, fun v h =>
    ⟨C.cokerDesc u v h, C.cokerDesc_cokerMap u v h,
      fun w hw => C.cokerMap_epi u w _ (hw.trans (C.cokerDesc_cokerMap u v h).symm)⟩⟩


private theorem comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply cancel_left (a := C.comp g f)
  rw [← C.comp_add, C.add_neg, C.comp_zero, C.add_neg]

private theorem split_kernel {X Y : C.Obj} (p : C.Hom X Y) (s : C.Hom Y X)
    (hs : C.comp p s = C.id Y) :
    ∃ t : C.Hom X (C.kerObj p),
      C.add (C.comp s p) (C.comp (C.kerMap p) t) = C.id X := by
  let v := C.add (C.id X) (C.neg (C.comp s p))
  have hv : C.comp p v = C.zero := by
    simp [v, C.comp_add, comp_neg, ← C.comp_assoc, hs, C.add_neg]
  refine ⟨C.kerLift p v hv, ?_⟩
  rw [C.kerMap_kerLift]
  dsimp [v]
  rw [← C.add_assoc, C.add_comm (C.comp s p) (C.id X), C.add_assoc, C.add_neg, add_zero]

private def crossSection (F : EndoFunctor C) (A B : C.Obj) :
    C.Hom (C.biprod (F.obj A) (F.obj B)) (F.obj (C.biprod A B)) :=
  C.add (C.comp (F.map C.inl) C.fst) (C.comp (F.map C.inr) C.snd)

private theorem fst_section (F : EndoFunctor C) (hF : IsReduced F) (A B : C.Obj) :
    C.comp (F.map C.fst) (crossSection F A B) = C.fst := by
  simp [crossSection, C.comp_add, ← C.comp_assoc, ← F.map_comp, F.map_id, map_zero F hF]

private theorem snd_section (F : EndoFunctor C) (hF : IsReduced F) (A B : C.Obj) :
    C.comp (F.map C.snd) (crossSection F A B) = C.snd := by
  simp [crossSection, C.comp_add, ← C.comp_assoc, ← F.map_comp, F.map_id, map_zero F hF]

private theorem cross_split (F : EndoFunctor C) (hF : IsReduced F) (A B : C.Obj) :
    C.comp (crossProj F A B) (crossSection F A B) = C.id _ := by
  apply biprod_ext <;>
    simp [← C.comp_assoc, crossProj, fst_section F hF, snd_section F hF]

private theorem fst_cross (F : EndoFunctor C) (A B : C.Obj) :
    C.comp (F.map C.fst) (crossEffectInc F A B) = C.zero := by
  have h := congrArg (C.comp (C.fst (X := F.obj A) (Y := F.obj B)))
    (C.comp_kerMap (crossProj F A B))
  simpa [← C.comp_assoc, crossProj, crossEffectInc, crossEffectObj] using h

private theorem snd_cross (F : EndoFunctor C) (A B : C.Obj) :
    C.comp (F.map C.snd) (crossEffectInc F A B) = C.zero := by
  have h := congrArg (C.comp (C.snd (X := F.obj A) (Y := F.obj B)))
    (C.comp_kerMap (crossProj F A B))
  simpa [← C.comp_assoc, crossProj, crossEffectInc, crossEffectObj] using h

@[local simp] private theorem fold_inl (A : C.Obj) :
    C.comp (nabla C A) C.inl = C.id A := by simp [nabla, C.add_comp]

@[local simp] private theorem fold_inr (A : C.Obj) :
    C.comp (nabla C A) C.inr = C.id A := by simp [nabla, C.add_comp]

private theorem fold_pair {A Z : C.Obj} (f g : C.Hom Z A) :
    C.comp (nabla C A) (prodLift C f g) = C.add f g := by
  simp [nabla, C.add_comp]

private def sumProj (F : EndoFunctor C) (A : C.Obj) :
    C.Hom (F.obj (C.biprod A A)) (F.obj A) :=
  C.add (F.map C.fst) (F.map C.snd)

private theorem fold_section (F : EndoFunctor C) (A : C.Obj) :
    C.comp (F.map (nabla C A)) (crossSection F A A) = nabla C (F.obj A) := by
  simp [crossSection, C.comp_add, ← C.comp_assoc, ← F.map_comp, F.map_id]
  rfl

private theorem fold_section_proj (F : EndoFunctor C) (A : C.Obj) :
    C.comp (F.map (nabla C A)) (C.comp (crossSection F A A) (crossProj F A A)) =
      sumProj F A := by
  rw [← C.comp_assoc, fold_section]
  exact fold_pair _ _

private theorem rel_iff (F : EndoFunctor C) (hF : IsReduced F) (A Z : C.Obj)
    (v : C.Hom (F.obj A) Z) :
    C.comp v (additivizationRel F A) = C.zero ↔
      C.comp v (F.map (nabla C A)) = C.comp v (sumProj F A) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := split_kernel (crossProj F A A) (crossSection F A A)
      (cross_split F hF A A)
    change C.Hom (F.obj (C.biprod A A)) (crossEffectObj F A A) at t
    change C.add (C.comp (crossSection F A A) (crossProj F A A))
      (C.comp (crossEffectInc F A A) t) = C.id _ at ht
    calc
      C.comp v (F.map (nabla C A)) =
          C.comp (C.comp v (F.map (nabla C A))) (C.id _) := (C.comp_id _).symm
      _ = C.comp v (sumProj F A) := by
        rw [← ht, C.comp_add, C.comp_assoc, fold_section_proj, ← C.comp_assoc
          (C.comp v (F.map (nabla C A))), C.comp_assoc v]
        change C.add (C.comp v (sumProj F A)) (C.comp (C.comp v (additivizationRel F A)) t) = _
        rw [h, C.zero_comp, add_zero]
  · intro h
    have e := congrArg (fun u => C.comp u (crossEffectInc F A A)) h
    simpa [C.comp_assoc, additivizationRel, sumProj, C.add_comp, fst_cross, snd_cross]
      using e

private theorem rel_coeq (F : EndoFunctor C) (hF : IsReduced F) (A Q : C.Obj)
    (q : C.Hom (F.obj A) Q) (hq : IsCoker C (additivizationRel F A) q) :
    IsCoequalizer C (F.map (nabla C A)) (sumProj F A) q :=
  ⟨(rel_iff F hF A Q q).mp hq.1, fun v h =>
    hq.2 v ((rel_iff F hF A _ v).mpr h)⟩

private theorem map_add_after (F : EndoFunctor C) {X Y Z : C.Obj}
    (v : C.Hom (F.obj Y) Z)
    (hv : C.comp v (F.map (nabla C Y)) = C.comp v (sumProj F Y))
    (f g : C.Hom X Y) :
    C.comp v (F.map (C.add f g)) = C.add (C.comp v (F.map f)) (C.comp v (F.map g)) := by
  have e := congrArg (fun u => C.comp u (F.map (prodLift C f g))) hv
  simpa [C.comp_assoc, sumProj, C.comp_add, C.add_comp, ← F.map_comp, fold_pair] using e


private noncomputable def quotientMap (F : EndoFunctor C) (R : C.Obj → C.Obj)
    (u : ∀ X, C.Hom (R X) (F.obj X))
    (hu : ∀ {X Y} (f : C.Hom X Y),
      C.comp (C.comp (C.cokerMap (u Y)) (F.map f)) (u X) = C.zero)
    {X Y : C.Obj} (f : C.Hom X Y) :
    C.Hom (C.cokerObj (u X)) (C.cokerObj (u Y)) :=
  C.cokerDesc (u X) _ (hu f)

private theorem quotientMap_fac (F : EndoFunctor C) (R : C.Obj → C.Obj)
    (u : ∀ X, C.Hom (R X) (F.obj X))
    (hu : ∀ {X Y} (f : C.Hom X Y),
      C.comp (C.comp (C.cokerMap (u Y)) (F.map f)) (u X) = C.zero)
    {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (quotientMap F R u hu f) (C.cokerMap (u X)) =
      C.comp (C.cokerMap (u Y)) (F.map f) :=
  C.cokerDesc_cokerMap _ _ _

private noncomputable def quotient (F : EndoFunctor C) (R : C.Obj → C.Obj)
    (u : ∀ X, C.Hom (R X) (F.obj X))
    (hu : ∀ {X Y} (f : C.Hom X Y),
      C.comp (C.comp (C.cokerMap (u Y)) (F.map f)) (u X) = C.zero) : EndoFunctor C where
  obj X := C.cokerObj (u X)
  map := quotientMap F R u hu
  map_id X := C.cokerMap_epi (u X) _ _ (by simp [quotientMap_fac, F.map_id])
  map_comp g f := C.cokerMap_epi (u _) _ _ (by
    simp [C.comp_assoc, quotientMap_fac, F.map_comp, ← C.comp_assoc (quotientMap F R u hu g)])

private noncomputable def quotientNat (F : EndoFunctor C) (R : C.Obj → C.Obj)
    (u : ∀ X, C.Hom (R X) (F.obj X))
    (hu : ∀ {X Y} (f : C.Hom X Y),
      C.comp (C.comp (C.cokerMap (u Y)) (F.map f)) (u X) = C.zero) :
    NatTrans F (quotient F R u hu) where
  app X := C.cokerMap (u X)
  naturality := quotientMap_fac F R u hu

private def PointwiseEpi {F G : EndoFunctor C} (q : NatTrans F G) : Prop :=
  ∀ (X : C.Obj) {Z : C.Obj} (v w : C.Hom (G.obj X) Z),
    C.comp v (q.app X) = C.comp w (q.app X) → v = w

private theorem nat_ext {F G : EndoFunctor C} {a b : NatTrans F G}
    (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a
  cases b
  congr
  exact funext h

private theorem factor {F G H : EndoFunctor C} (q : NatTrans F G) (hq : PointwiseEpi q)
    (α : NatTrans F H)
    (h : ∀ X, ∃ v : C.Hom (G.obj X) (H.obj X), C.comp v (q.app X) = α.app X) :
    ∃ β : NatTrans G H, NatTrans.comp β q = α ∧
      ∀ γ : NatTrans G H, NatTrans.comp γ q = α → γ = β := by
  classical
  choose v hv using h
  let β : NatTrans G H :=
    ⟨v, fun {X Y} f => hq X _ _ (by
      simp only [C.comp_assoc, hv, q.naturality, ← C.comp_assoc (v Y), α.naturality])⟩
  have he : NatTrans.comp β q = α := nat_ext hv
  refine ⟨β, he, ?_⟩
  intro γ hγ
  exact nat_ext fun X => hq X _ _
    (congrArg (fun τ : NatTrans F H => τ.app X) (hγ.trans he.symm))

private theorem factor_coker {F G H : EndoFunctor C} (q : NatTrans F G)
    {R : C.Obj → C.Obj} {u : ∀ X, C.Hom (R X) (F.obj X)}
    (hq : ∀ X, IsCoker C (u X) (q.app X)) (α : NatTrans F H)
    (h : ∀ X, C.comp (α.app X) (u X) = C.zero) :
    ∃ β : NatTrans G H, NatTrans.comp β q = α ∧
      ∀ γ : NatTrans G H, NatTrans.comp γ q = α → γ = β :=
  factor q (fun X {_} v w => epi_of_coker (hq X) (f := v) (g := w)) α
    (fun X => let ⟨v, hv, _⟩ := (hq X).2 _ (h X); ⟨v, hv⟩)

private theorem nat_fold {F H : EndoFunctor C} (α : NatTrans F H)
    (hH : IsAdditive H) (X : C.Obj) :
    C.comp (α.app X) (F.map (nabla C X)) =
      C.add (C.comp (α.app X) (F.map C.fst)) (C.comp (α.app X) (F.map C.snd)) := by
  rw [← α.naturality]
  change C.comp (H.map (C.add C.fst C.snd)) _ = _
  rw [hH, C.add_comp, α.naturality, α.naturality]

private theorem rel_stable (F : EndoFunctor C) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.comp (C.cokerMap (additivizationRel F Y)) (F.map f))
      (additivizationRel F X) = C.zero := by
  let d := prodLift C (C.comp f C.fst) (C.comp f C.snd)
  have hf : C.comp f (nabla C X) = C.comp (nabla C Y) d := by
    rw [fold_pair]
    exact C.comp_add _ _ _
  have hd : C.comp (crossProj F Y Y) (C.comp (F.map d) (crossEffectInc F X X)) =
      C.zero := by
    rw [crossProj, pair_comp]
    simp [← C.comp_assoc, ← F.map_comp, d]
    rw [F.map_comp, F.map_comp]
    simp [C.comp_assoc, fst_cross, snd_cross, pair_zero]
  let t : C.Hom (crossEffectObj F X X) (crossEffectObj F Y Y) := C.kerLift (crossProj F Y Y) _ hd
  have ht : C.comp (crossEffectInc F Y Y) t = C.comp (F.map d) (crossEffectInc F X X) :=
    C.kerMap_kerLift _ _ _
  have e : C.comp (F.map f) (additivizationRel F X) =
      C.comp (additivizationRel F Y) t := by
    change C.comp (F.map f) (C.comp (F.map (nabla C X)) (crossEffectInc F X X)) =
      C.comp (C.comp (F.map (nabla C Y)) (crossEffectInc F Y Y)) t
    rw [← C.comp_assoc, ← F.map_comp, hf, F.map_comp, C.comp_assoc, ← ht, ← C.comp_assoc]
  rw [C.comp_assoc, e, ← C.comp_assoc, C.cokerMap_comp, C.zero_comp]

private theorem first (F : EndoFunctor C) (hF : IsReduced F) :
    ∃ (Fadd : EndoFunctor C) (q : NatTrans F Fadd),
      (∀ A : C.Obj, IsCoker C (additivizationRel F A) (q.app A)) ∧
      IsUniversalAdditivization F Fadd q := by
  let G := quotient F (fun X => crossEffectObj F X X) (additivizationRel F) (rel_stable F)
  let q := quotientNat F (fun X => crossEffectObj F X X) (additivizationRel F) (rel_stable F)
  have hq (X : C.Obj) : IsCoker C (additivizationRel F X) (q.app X) :=
    chosen_coker _
  refine ⟨G, q, hq, ?_, ?_⟩
  · intro X Y f g
    apply epi_of_coker (hq X)
    change C.comp (G.map (C.add f g)) (q.app X) = C.comp (C.add (G.map f) (G.map g)) (q.app X)
    rw [C.add_comp, q.naturality, q.naturality, q.naturality]
    exact map_add_after F _ ((rel_coeq F hF Y _ _ (hq Y)).1) f g
  · intro H hH α
    apply factor_coker q hq α
    intro X
    apply (rel_iff F hF X _ _).mpr
    rw [nat_fold α hH, sumProj, C.comp_add]


private theorem nat_fold_comp {U V H : EndoFunctor C}
    (α : NatTrans (EndoFunctor.comp U V) H) (hH : IsAdditive H)
    {X T : C.Obj} (t : C.Hom T (U.obj (V.obj (C.biprod X X)))) :
    let a : C.Hom (U.obj (V.obj X)) (H.obj X) := α.app X
    C.comp a (C.comp (U.map (V.map (nabla C X))) t) =
      C.add (C.comp a (C.comp (U.map (V.map C.fst)) t))
        (C.comp a (C.comp (U.map (V.map C.snd)) t)) := by
  intro a
  have h : C.comp a (U.map (V.map (nabla C X))) =
      C.add (C.comp a (U.map (V.map C.fst))) (C.comp a (U.map (V.map C.snd))) :=
    nat_fold α hH X
  have e := congrArg (fun u => C.comp u t) h
  simpa only [C.add_comp, C.comp_assoc] using e

private theorem kills_outer {U V H : EndoFunctor C}
    (hV : IsReduced V)
    (α : NatTrans (EndoFunctor.comp U V) H) (hH : IsAdditive H) (X : C.Obj) :
    C.comp (α.app X) (additivizationRel U (V.obj X)) = C.zero := by
  have e := nat_fold_comp α hH (C.comp (U.map (crossSection V X X))
    (crossEffectInc U (V.obj X) (V.obj X)))
  dsimp only at e
  rw [← C.comp_assoc (U.map (V.map (nabla C X))),
    ← C.comp_assoc (U.map (V.map (C.fst (X := X) (Y := X)))),
    ← C.comp_assoc (U.map (V.map (C.snd (X := X) (Y := X)))),
    ← U.map_comp, ← U.map_comp, ← U.map_comp,
    fold_section, fst_section V hV, snd_section V hV] at e
  simp only [fst_cross, snd_cross] at e
  let a : C.Hom (U.obj (V.obj X)) (H.obj X) := α.app X
  have ea : C.comp a (additivizationRel U (V.obj X)) =
      C.add (C.comp a C.zero) (C.comp a C.zero) := e
  have h : C.comp a (additivizationRel U (V.obj X)) = C.zero := by simpa using ea
  exact h

private theorem comp_equalize {U V H : EndoFunctor C}
    (hV : IsReduced V) (α : NatTrans (EndoFunctor.comp U V) H)
    (hH : IsAdditive H) (X : C.Obj) :
    C.comp (α.app X) (U.map (V.map (nabla C X))) =
      C.comp (α.app X) (U.map (sumProj V X)) := by
  have e := nat_fold_comp α hH (U.map (C.comp (crossSection V X X) (crossProj V X X)))
  dsimp only at e
  simp only [← U.map_comp] at e
  rw [fold_section_proj, ← C.comp_assoc (V.map (C.fst (X := X) (Y := X))),
    ← C.comp_assoc (V.map (C.snd (X := X) (Y := X))),
    fst_section V hV, snd_section V hV] at e
  simp only [crossProj, fst_pair, snd_pair] at e
  exact (nat_fold α hH X).trans e.symm

private theorem reduced_target {F G : EndoFunctor C}
    (q : NatTrans F G) (hq : PointwiseEpi q) (hF : IsReduced F) : IsReduced G := by
  apply hq C.zeroObj
  simp [zero_of_zero_obj hF (q.app C.zeroObj)]

private theorem second (U V Ua Va : EndoFunctor C)
    (p : NatTrans U Ua) (q : NatTrans V Va)
    (_hU : IsReduced U) (hV : IsReduced V) (hpres : PreservesReflCoequalizers U)
    (hp : ∀ X, IsCoker C (additivizationRel U X) (p.app X))
    (hq : ∀ X, IsCoker C (additivizationRel V X) (q.app X))
    (haU : IsAdditive Ua) (haV : IsAdditive Va) :
    IsUniversalAdditivization (EndoFunctor.comp U V) (EndoFunctor.comp Ua Va)
      (NatTrans.comp (NatTrans.whiskerRight p Va) (NatTrans.whiskerLeft U q)) := by
  have hco (X : C.Obj) : IsCoequalizer C (U.map (V.map (nabla C X)))
      (U.map (sumProj V X)) (U.map (q.app X)) := by
    apply hpres _ _ (V.map C.inl) _
    · rw [← V.map_comp, fold_inl, V.map_id]
    · simp [sumProj, C.add_comp, ← V.map_comp, V.map_id, map_zero V hV]
    · exact rel_coeq V hV X _ _ (hq X)
  let a := NatTrans.whiskerLeft U q
  let b := NatTrans.whiskerRight p Va
  have hea : PointwiseEpi a := fun X {_} v w =>
    epi_of_coeq (hco X) (f := v) (g := w)
  have heb : PointwiseEpi b := fun X {_} v w =>
    epi_of_coker (hp (Va.obj X)) (f := v) (g := w)
  have hVa := reduced_target q (fun X {_} v w => epi_of_coker (hq X) (f := v) (g := w)) hV
  refine ⟨?_, ?_⟩
  · intro X Y f g
    change Ua.map (Va.map (C.add f g)) = C.add (Ua.map (Va.map f)) (Ua.map (Va.map g))
    rw [haV, haU]
  · intro H hH α
    obtain ⟨γ, hγ, _⟩ := factor a hea α (fun X => by
      obtain ⟨v, hv, _⟩ := (hco X).2 _ (comp_equalize hV α hH X)
      exact ⟨v, hv⟩)
    apply factor (NatTrans.comp b a)
    · intro X _ v w h
      apply heb X
      apply hea X
      simpa only [NatTrans.comp, C.comp_assoc] using h
    · intro X
      obtain ⟨v, hv, _⟩ := (hp (Va.obj X)).2 _ (kills_outer hVa γ hH X)
      refine ⟨v, ?_⟩
      change C.comp v (C.comp (p.app (Va.obj X)) (U.map (q.app X))) = α.app X
      rw [← C.comp_assoc, hv]
      exact congrArg (fun τ : NatTrans (EndoFunctor.comp U V) H => τ.app X) hγ


private theorem neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply cancel_left (a := C.comp g f)
  rw [← C.add_comp, C.add_neg, C.zero_comp, C.add_neg]

private theorem split_coker {A B Q : C.Obj} (u : C.Hom A B) (q : C.Hom B Q)
    (huq : IsCoker C u q) (r : C.Hom B A) (hr : C.comp r u = C.id A) :
    ∃ t : C.Hom Q B, C.add (C.comp u r) (C.comp t q) = C.id B := by
  let v := C.add (C.id B) (C.neg (C.comp u r))
  have hv : C.comp v u = C.zero := by
    simp [v, C.add_comp, neg_comp, C.comp_assoc, hr, C.add_neg]
  obtain ⟨t, ht, _⟩ := huq.2 v hv
  refine ⟨t, ?_⟩
  rw [ht]
  dsimp [v]
  rw [← C.add_assoc, C.add_comm (C.comp u r) (C.id B), C.add_assoc, C.add_neg, add_zero]

private theorem zero_coker_id (A B : C.Obj) :
    IsCoker C (C.zero : C.Hom A B) (C.id B) := by
  exact ⟨C.comp_zero _, fun v _ => ⟨v, C.comp_id v, fun w hw => (C.comp_id w).symm.trans hw⟩⟩

private theorem fst_coker_inr (X Y : C.Obj) :
    IsCoker C (C.inr (X := X) (Y := Y)) C.fst := by
  refine ⟨C.fst_inr, fun v hv => ⟨C.comp v C.inl, ?_, ?_⟩⟩
  · have h := congrArg (C.comp v) (C.biprod_id (X := X) (Y := Y))
    simpa [C.comp_add, ← C.comp_assoc, hv] using h
  · intro w hw
    simpa [C.comp_assoc] using congrArg (fun t => C.comp t C.inl) hw

private theorem map_biprod_id (F : EndoFunctor C) (hF : IsReduced F)
    (hp : PreservesCokernels F) (X Y : C.Obj) :
    C.add (C.comp (F.map (C.inl (X := X) (Y := Y))) (F.map C.fst))
      (C.comp (F.map C.inr) (F.map C.snd)) = C.id _ := by
  have hi : C.comp (F.map C.snd) (F.map (C.inr (X := X) (Y := Y))) = C.id _ := by
    rw [← F.map_comp, C.snd_inr, F.map_id]
  obtain ⟨t, ht⟩ := split_coker _ _ (hp _ _ (fst_coker_inr X Y)) _ hi
  have e := congrArg (fun u => C.comp u (F.map (C.inl (X := X) (Y := Y)))) ht
  have he : t = F.map (C.inl (X := X) (Y := Y)) := by
    simpa [C.add_comp, C.comp_assoc, ← F.map_comp, F.map_id, map_zero F hF] using e
  rw [he, C.add_comm] at ht
  exact ht

private theorem third (F : EndoFunctor C) (hp : PreservesCokernels F) :
    IsReduced F ∧ IsAdditive F := by
  have hz : F.map (C.zero : C.Hom C.zeroObj C.zeroObj) = C.zero := by
    simpa only [F.map_id, C.id_comp] using
      (hp _ _ (zero_coker_id (C := C) C.zeroObj C.zeroObj)).1
  have hF : IsReduced F := by
    rw [OMA.S_mo_362283.IsReduced, IsZeroObj, ← F.map_id, C.zeroObj_id, hz]
  refine ⟨hF, ?_⟩
  intro X Y f g
  have e := congrArg (fun u => C.comp (F.map (nabla C Y))
    (C.comp u (F.map (prodLift C f g)))) (map_biprod_id F hF hp Y Y)
  symm
  simpa [C.add_comp, C.comp_add, C.comp_assoc, ← C.comp_assoc (F.map (nabla C Y)),
    ← F.map_comp, F.map_id, fold_pair, ← C.comp_assoc (nabla C Y)] using e


private theorem split_coker_iso {A B Q : C.Obj} (u : C.Hom A B) (q : C.Hom B Q)
    (huq : IsCoker C u q) (r : C.Hom B A) (hr : C.comp r u = C.id A) :
    IsIso C (prodLift C r q) := by
  obtain ⟨t, ht⟩ := split_coker u q huq r hr
  have hqt : C.comp q t = C.id Q := by
    apply epi_of_coker huq
    have e := congrArg (C.comp q) ht
    simpa [C.comp_add, ← C.comp_assoc, huq.1] using e
  have hrt : C.comp r t = C.zero := by
    apply epi_of_coker huq
    have e := congrArg (C.comp r) ht
    have e' : C.add r (C.comp (C.comp r t) q) = C.add r (C.comp C.zero q) := by
      simpa [C.comp_add, ← C.comp_assoc, hr] using e
    exact cancel_left e'
  refine ⟨C.add (C.comp u C.fst) (C.comp t C.snd), ?_, ?_⟩
  · simpa [C.add_comp, C.comp_assoc] using ht
  · apply biprod_ext
    · simp [← C.comp_assoc, C.comp_add, hr, hrt]
    · simp [← C.comp_assoc, C.comp_add, huq.1, hqt]

private theorem iso_coker_zero {A B Q : C.Obj} (q : C.Hom B Q)
    (u : C.Hom A B) (hu : u = C.zero) (hq : IsCoker C u q) : IsIso C q := by
  rw [hu] at hq
  obtain ⟨s, hs, _⟩ := hq.2 (C.id B) (C.comp_zero _)
  refine ⟨s, hs, ?_⟩
  apply epi_of_coker hq
  simp [C.comp_assoc, hs]

private theorem zero_cross (F : EndoFunctor C) :
    IsZeroObj C (crossEffectObj F C.zeroObj C.zeroObj) := by
  let Z := C.zeroObj
  have hZ : IsZeroObj C Z := C.zeroObj_id
  have hB : IsZeroObj C (C.biprod Z Z) := by
    have e := C.biprod_id (X := Z) (Y := Z)
    rw [zero_to_zero_obj hZ (C.fst (X := Z) (Y := Z)),
      zero_to_zero_obj hZ (C.snd (X := Z) (Y := Z))] at e
    change C.id (C.biprod Z Z) = C.zero
    simpa using e.symm
  have hi : C.comp (C.inl (X := Z) (Y := Z)) C.fst = C.id (C.biprod Z Z) :=
    (zero_of_zero_obj hB _).trans hB.symm
  have hk : crossEffectInc F Z Z = C.zero := by
    have e := congrArg (C.comp (F.map (C.inl (X := Z) (Y := Z)))) (fst_cross F Z Z)
    simpa [← C.comp_assoc, ← F.map_comp, hi, F.map_id] using e
  change C.id (crossEffectObj F Z Z) = C.zero
  apply C.kerMap_mono (crossProj F Z Z)
  change C.comp (crossEffectInc F Z Z) (C.id _) = C.comp (crossEffectInc F Z Z) C.zero
  simp [hk]

private def toZero (F : EndoFunctor C) (X : C.Obj) : C.Hom (F.obj X) (F.obj C.zeroObj) :=
  F.map C.zero

private def fromZero (F : EndoFunctor C) (X : C.Obj) : C.Hom (F.obj C.zeroObj) (F.obj X) :=
  F.map C.zero

private theorem fromZero_stable (F : EndoFunctor C) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.comp (C.cokerMap (fromZero F Y)) (F.map f)) (fromZero F X) = C.zero := by
  rw [C.comp_assoc]
  have e : C.comp (F.map f) (fromZero F X) = fromZero F Y := by
    simp [fromZero, ← F.map_comp]
  rw [e, C.cokerMap_comp]

private theorem fourth (F : EndoFunctor C) :
    IsZeroObj C (crossEffectObj F C.zeroObj C.zeroObj) ∧
    IsIso C (C.cokerMap (additivizationRel F C.zeroObj)) ∧
    ∃ (Fbar : EndoFunctor C) (p : NatTrans F Fbar),
      IsReduced Fbar ∧
      ∀ A : C.Obj,
        IsCoker C (F.map (C.zero (X := C.zeroObj) (Y := A))) (p.app A) ∧
        IsIso C (prodLift C (F.map (C.zero (X := A) (Y := C.zeroObj))) (p.app A)) := by
  let G := quotient F (fun _ => F.obj C.zeroObj) (fromZero F) (fromZero_stable F)
  let p := quotientNat F (fun _ => F.obj C.zeroObj) (fromZero F) (fromZero_stable F)
  have hp (X : C.Obj) : IsCoker C (fromZero F X) (p.app X) := chosen_coker _
  refine ⟨zero_cross F, ?_, G, p, ?_, ?_⟩
  · exact iso_coker_zero _ _ (zero_of_zero_obj (zero_cross F) _) (chosen_coker _)
  · have hu : fromZero F C.zeroObj = C.id (F.obj C.zeroObj) := by
      rw [fromZero, ← C.zeroObj_id, F.map_id]
    have hz : p.app C.zeroObj = C.zero := by
      have e := (hp C.zeroObj).1
      rwa [hu, C.comp_id] at e
    change C.id (G.obj C.zeroObj) = C.zero
    apply epi_of_coker (hp C.zeroObj)
    simp [hz]
  · intro X
    refine ⟨hp X, split_coker_iso (fromZero F X) (p.app X) (hp X) (toZero F X) ?_⟩
    simp [fromZero, toZero, ← F.map_comp, ← C.zeroObj_id, F.map_id]


end OMA.Mo362283

theorem OMA.solution : type_of% @OMA.S_mo_362283.main := by
  intro C
  exact ⟨OMA.Mo362283.first, OMA.Mo362283.second, OMA.Mo362283.third, OMA.Mo362283.fourth⟩
