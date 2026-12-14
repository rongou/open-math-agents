import OMAStatements.S_mo_511568
import Mathlib

-- Problem: mo-511568
-- Upstream: https://mathoverflow.net/questions/511568
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.AuxA
open OMA.S_mo_511568

theorem A_ntExt {C : SmallCat} {P Q : Presheaf C} {α β : NatTrans P Q} (h : α.app = β.app) :
    α = β := by
  cases α; cases β; cases h; rfl

def A_Psi {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj) :
    (lan F (yoneda C v)).obj d → D.Hom d (F.obj v) :=
  Quot.lift (fun p => D.comp p.2.1 (F.map p.2.2)) (fun _ _ r => by
    cases r with
    | step f g x =>
      exact Eq.trans (D.assoc g (F.map f) (F.map x)) (congrArg (D.comp g) (F.map_comp f x)).symm)

theorem A_psi_eq {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj)
    (q : (lan F (yoneda C v)).obj d) :
    q = Quot.mk (LanRel F (yoneda C v) d) ⟨v, A_Psi F v d q, C.id v⟩ := by
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨c, g, h⟩ := p
    have := Quot.sound (LanRel.step (F := F) (X := yoneda C v) (d := d) h g (C.id v))
    exact (congrArg (fun k : C.Hom c v => Quot.mk (LanRel F (yoneda C v) d) ⟨c, g, k⟩)
      (C.comp_id h)).symm.trans this.symm

theorem A_unit_eq {C D : SmallCat} (F : CatFunctor C D) (v u : C.Obj) (f : C.Hom u v) :
    (lanUnit F (yoneda C v)).app u f =
      Quot.mk (LanRel F (yoneda C v) (F.obj u)) ⟨v, F.map f, C.id v⟩ :=
  (A_psi_eq F v (F.obj u) ((lanUnit F (yoneda C v)).app u f)).trans
    (congrArg (fun k => Quot.mk (LanRel F (yoneda C v) (F.obj u)) ⟨v, k, C.id v⟩)
      (D.id_comp (F.map f)))

theorem A_mk_inj {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj)
    (k l : D.Hom d (F.obj v))
    (h : Quot.mk (LanRel F (yoneda C v) d) ⟨v, k, C.id v⟩ =
      Quot.mk (LanRel F (yoneda C v) d) ⟨v, l, C.id v⟩) : k = l := by
  have := congrArg (A_Psi F v d) h
  have e1 : A_Psi F v d (Quot.mk (LanRel F (yoneda C v) d) ⟨v, k, C.id v⟩) = k :=
    Eq.trans (congrArg (D.comp k) (F.map_id v)) (D.comp_id k)
  have e2 : A_Psi F v d (Quot.mk (LanRel F (yoneda C v) d) ⟨v, l, C.id v⟩) = l :=
    Eq.trans (congrArg (D.comp l) (F.map_id v)) (D.comp_id l)
  exact (e1.symm.trans this).trans e2

theorem A_unit_congr {C D : SmallCat} (F : CatFunctor C D) (v u : C.Obj) (f g : C.Hom u v)
    (h : F.map f = F.map g) :
    (lanUnit F (yoneda C v)).app u f = (lanUnit F (yoneda C v)).app u g :=
  (A_unit_eq F v u f).trans
    ((congrArg (fun k => Quot.mk (LanRel F (yoneda C v) (F.obj u)) ⟨v, k, C.id v⟩) h).trans
      (A_unit_eq F v u g).symm)

theorem A_unit_inj {C D : SmallCat} (F : CatFunctor C D) (v u : C.Obj) (f g : C.Hom u v)
    (h : (lanUnit F (yoneda C v)).app u f = (lanUnit F (yoneda C v)).app u g) :
    F.map f = F.map g :=
  A_mk_inj F v _ _ _ ((A_unit_eq F v u f).symm.trans (h.trans (A_unit_eq F v u g)))

theorem A_part1 : ∀ (C D : SmallCat) (F : CatFunctor C D),
      (∀ (X : Presheaf C) (Y : Presheaf D),
        (∀ α : NatTrans (lan F X) Y, lanAdjBackward F X Y (lanAdjForward F X Y α) = α) ∧
        (∀ β : NatTrans X (precomp F Y), lanAdjForward F X Y (lanAdjBackward F X Y β) = β)) ∧
      (∀ v : C.Obj,
        ((lanUnit F (yoneda C v)).IsMonic ↔
          ∀ u : C.Obj, Function.Injective (F.map (X := u) (Y := v))) ∧
        ((lanUnit F (yoneda C v)).IsIso ↔
          ∀ u : C.Obj, Function.Bijective (F.map (X := u) (Y := v)))) := by
  intro C D F
  refine ⟨fun X Y => ⟨fun α => ?_, fun β => ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · apply A_ntExt
    funext d q
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨c, g, x⟩ := p
      exact (α.naturality g (Quot.mk (LanRel F X (F.obj c)) ⟨c, D.id (F.obj c), x⟩)).trans
        (congrArg (fun k => α.app d (Quot.mk (LanRel F X d) ⟨c, k, x⟩)) (D.comp_id g))
  · apply A_ntExt
    funext c x
    exact Y.map_id _ _
  · constructor
    · intro h u f g hfg
      exact h u (A_unit_congr F v u f g hfg)
    · intro h u f g hfg
      exact h u (A_unit_inj F v u f g hfg)
  · constructor
    · intro h u
      refine ⟨fun f g hfg => (h u).1 (A_unit_congr F v u f g hfg), fun k => ?_⟩
      obtain ⟨f, hf⟩ := (h u).2 (Quot.mk (LanRel F (yoneda C v) (F.obj u)) ⟨v, k, C.id v⟩)
      exact ⟨f, A_mk_inj F v _ _ _ ((A_unit_eq F v u f).symm.trans hf)⟩
    · intro h u
      refine ⟨fun f g hfg => (h u).1 (A_unit_inj F v u f g hfg), fun q => ?_⟩
      obtain ⟨f, hf⟩ := (h u).2 (A_Psi F v _ q)
      exact ⟨f, (A_unit_eq F v u f).trans
        ((congrArg (fun k => Quot.mk (LanRel F (yoneda C v) (F.obj u)) ⟨v, k, C.id v⟩) hf).trans
          (A_psi_eq F v _ q).symm)⟩

theorem A_ff_iso {C D : SmallCat} (F : CatFunctor C D) (hF : F.FullyFaithful)
    (X : Presheaf C) : (lanUnit F X).IsIso := by
  intro c0
  let Finv : ∀ {c : C.Obj}, D.Hom (F.obj c0) (F.obj c) → C.Hom c0 c :=
    fun {c} g => Function.surjInv (hF (X := c0) (Y := c)).2 g
  have hFi : ∀ {c : C.Obj} (g : D.Hom (F.obj c0) (F.obj c)), F.map (Finv g) = g :=
    fun {c} g => Function.surjInv_eq (hF (X := c0) (Y := c)).2 g
  have hcomp : ∀ {c' c : C.Obj} (f : C.Hom c' c) (g : D.Hom (F.obj c0) (F.obj c')),
      Finv (D.comp g (F.map f)) = C.comp (Finv g) f := by
    intro c' c f g
    apply (hF (X := c0) (Y := c)).1
    rw [hFi, F.map_comp, hFi]
  let Θ : (lan F X).obj (F.obj c0) → X.obj c0 :=
    Quot.lift (fun p => X.map (Finv p.2.1) p.2.2) (fun _ _ r => by
      cases r with
      | step f g x =>
        show X.map (Finv (D.comp g (F.map f))) x = X.map (Finv g) (X.map f x)
        rw [hcomp, X.map_comp])
  have hid : Finv (D.id (F.obj c0)) = C.id c0 := by
    apply (hF (X := c0) (Y := c0)).1
    rw [hFi, F.map_id]
  have left : Function.LeftInverse Θ ((lanUnit F X).app c0) := by
    intro x
    show X.map (Finv (D.id (F.obj c0))) x = x
    rw [hid, X.map_id]
  have right : Function.RightInverse Θ ((lanUnit F X).app c0) := by
    intro q
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨c, g, x⟩ := p
      show Quot.mk _ ⟨c0, D.id (F.obj c0), X.map (Finv g) x⟩ = Quot.mk (LanRel F X (F.obj c0)) ⟨c, g, x⟩
      have := Quot.sound (LanRel.step (F := F) (X := X) (d := F.obj c0) (Finv g) (D.id (F.obj c0)) x)
      exact this.symm.trans (congrArg (fun k => Quot.mk (LanRel F X (F.obj c0)) ⟨c, k, x⟩)
        ((D.id_comp _).trans (hFi g)))
  exact ⟨left.injective, right.surjective⟩

theorem A_monic_faithful {C D : SmallCat} (F : CatFunctor C D)
    (h : ∀ X : Presheaf C, (lanUnit F X).IsMonic) : F.Faithful := by
  intro X Y f g hfg
  exact h (yoneda C Y) X (A_unit_congr F Y X f g hfg)

theorem A_part4 : (∀ (C D : SmallCat) (F : CatFunctor C D),
        (F.FullyFaithful → ∀ X : Presheaf C, (lanUnit F X).IsIso) ∧
        ((∀ X : Presheaf C, (lanUnit F X).IsMonic) → F.Faithful)) ∧
      (bicyclicIncl.Faithful ∧ ¬ (lanUnit bicyclicIncl bicyclicTorsionPsh).IsMonic) ∧
      (crownToTerm.Faithful ∧ crownMobiusPsh.IsTorsionFree ∧
        (∀ {X Y : CrownCat.Obj} (f : CrownCat.Hom X Y),
          Function.Bijective (crownMobiusPsh.map f)) ∧
        ¬ (lanUnit crownToTerm crownMobiusPsh).IsMonic) := by
  have tf : crownMobiusPsh.IsTorsionFree := by
    intro X Y f a b h
    cases f <;> cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  refine ⟨fun C D F => ⟨A_ff_iso F, A_monic_faithful F⟩, ⟨?_, ?_⟩, ⟨?_, tf, ?_, ?_⟩⟩
  · intro X Y a b h
    exact Nat.add_left_cancel (n := 0) (congrFun h 0)
  · intro h
    have e : ∀ x : Fin 3,
        Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), EndNatCat.id (), x⟩ =
          Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), fun n => n - 1, ⟨2, by omega⟩⟩ := by
      intro x
      have := Quot.sound (LanRel.step (F := bicyclicIncl) (X := bicyclicTorsionPsh) (d := ())
        (c' := ()) (c := ()) (1 : Nat) (fun n => n - 1) x)
      have h1 : EndNatCat.comp (X := ()) (Y := ()) (Z := ()) (fun n : Nat => n - 1)
          (bicyclicIncl.map (X := ()) (Y := ()) (1 : Nat)) = EndNatCat.id () := by
        funext n
        show n + 1 - 1 = n
        omega
      exact (congrArg (fun k => Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), k, x⟩)
        h1).symm.trans this
    have h01 := h () (Eq.trans (e 0) (e 1).symm)
    exact absurd (congrArg Fin.val h01) (by decide)
  · intro X Y f g _
    cases f <;> cases g <;> rfl
  · intro X Y f
    refine ⟨tf f, fun b => ?_⟩
    cases f <;> first | exact ⟨b, rfl⟩ | exact ⟨!b, by cases b <;> rfl⟩
  · intro h
    have s : ∀ {c' c : CrownObj} (f : CrownHom c' c) (x : Bool),
        Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨c, (), x⟩ =
          Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨c', (), crownMobiusPsh.map f x⟩ :=
      fun f x => Quot.sound (LanRel.step (F := crownToTerm) (X := crownMobiusPsh) (d := ()) f () x)
    have chain := (s CrownHom.f0 true).trans ((s CrownHom.g0 true).symm.trans
      ((s CrownHom.g1 true).trans (s CrownHom.f1 false).symm))
    have := h CrownObj.a0 chain
    exact Bool.noConfusion this

end OMA.AuxA

namespace OMA.AuxB
open OMA.S_mo_511568

theorem B_ntExt {C : SmallCat} {P Q : Presheaf C} {α β : NatTrans P Q}
    (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  obtain ⟨a, _⟩ := α
  obtain ⟨b, _⟩ := β
  have hab : a = b := funext fun X => funext fun x => h X x
  subst hab
  rfl

theorem B_yeval_bij {C : SmallCat} (Q : Presheaf C) (d : C.Obj) :
    Function.Bijective (fun α : NatTrans (yoneda C d) Q => α.app d (C.id d)) := by
  constructor
  · intro α β h
    have h' : α.app d (C.id d) = β.app d (C.id d) := h
    apply B_ntExt
    intro e s
    have h1 : Q.map s (α.app d (C.id d)) = α.app e (C.comp s (C.id d)) := α.naturality s (C.id d)
    have h2 : Q.map s (β.app d (C.id d)) = β.app e (C.comp s (C.id d)) := β.naturality s (C.id d)
    have h1' : Q.map s (α.app d (C.id d)) = α.app e s :=
      h1.trans (congrArg (α.app e) (C.comp_id (s : C.Hom e d)))
    have h2' : Q.map s (β.app d (C.id d)) = β.app e s :=
      h2.trans (congrArg (β.app e) (C.comp_id (s : C.Hom e d)))
    exact h1'.symm.trans ((congrArg (Q.map s) h').trans h2')
  · intro q
    exact ⟨⟨fun e s => Q.map s q, fun f s => (Q.map_comp f s q).symm⟩, Q.map_id d q⟩

theorem B_fwd_bij {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (d : D.Obj) :
    Function.Bijective ((realYonedaFwd F v).app d) := by
  have hl : Function.LeftInverse ((realYonedaBwd F v).app d) ((realYonedaFwd F v).app d) := by
    intro x
    induction x using Quot.ind with
    | mk q =>
      obtain ⟨c, s, g⟩ := q
      exact (Quot.sound (RealRel.step (F := F) (P := yoneda C v) (d := d) g s (C.id v))).trans
        (congrArg (fun (t : C.Hom c v) => Quot.mk (RealRel F (yoneda C v) d) ⟨c, s, t⟩)
          (C.comp_id g : (yoneda C v).map g (C.id v) = g))
  have hr : Function.RightInverse ((realYonedaBwd F v).app d) ((realYonedaFwd F v).app d) := by
    intro s
    show (F.map (C.id v)).app d s = s
    rw [F.map_id]
    rfl
  exact ⟨hl.injective, hr.surjective⟩

def B_Phi {C D : SmallCat} (F0 : CatFunctor C D) (u v : C.Obj) :
    NatTrans ((PshFunctor.ofFunctor F0).obj u) (real (PshFunctor.ofFunctor F0) (yoneda C v)) →
      D.Hom (F0.obj u) (F0.obj v) :=
  fun α => (realYonedaFwd (PshFunctor.ofFunctor F0) v).app (F0.obj u) (α.app (F0.obj u) (D.id (F0.obj u)))

theorem B_iso_iff {C D : SmallCat} (F0 : CatFunctor C D) (v : C.Obj) :
    (realUnit (PshFunctor.ofFunctor F0) (yoneda C v)).IsIso ↔
      ∀ u, Function.Bijective (F0.map (X := u) (Y := v)) := by
  have key : ∀ u, Function.Bijective (F0.map (X := u) (Y := v)) ↔
      Function.Bijective ((realUnit (PshFunctor.ofFunctor F0) (yoneda C v)).app u) := by
    intro u
    have hΦ : Function.Bijective (B_Phi F0 u v) :=
      (B_fwd_bij _ v (F0.obj u)).comp (B_yeval_bij _ (F0.obj u))
    have hk : (B_Phi F0 u v) ∘ (realUnit (PshFunctor.ofFunctor F0) (yoneda C v)).app u
        = F0.map (X := u) (Y := v) := funext fun g => D.id_comp (F0.map g)
    rw [← hk]
    exact hΦ.of_comp_iff' _
  exact ⟨fun h u => (key u).2 (h u), fun h u => (key u).1 (h u)⟩

theorem B_carr0 {C D : SmallCat} (F0 : CatFunctor C D) :
    ¬ Nonempty (CarrOb (PshFunctor.ofFunctor F0)) ↔ F0.FullyFaithful := by
  constructor
  · intro h X Y
    exact Classical.byContradiction fun hb =>
      h ⟨⟨(Y, false), fun hiso => hb ((B_iso_iff F0 Y).1 hiso X)⟩⟩
  · intro hff hne
    obtain ⟨⟨p, hp⟩⟩ := hne
    exact hp ((B_iso_iff F0 p.1).2 fun u => hff (X := u) (Y := p.1))

theorem B_realUnit_eq {C D : SmallCat} (G : PshFunctor C D) {u v : C.Obj} (g : C.Hom u v) :
    (realUnit G (yoneda C v)).app u g = NatTrans.comp (G.map g) (realYonedaBwd G v) :=
  B_ntExt fun d s =>
    ((congrArg (fun (t : C.Hom u v) => Quot.mk (RealRel G (yoneda C v) d) ⟨u, s, t⟩) (C.comp_id g)).symm).trans
      (Quot.sound (RealRel.step (P := yoneda C v) g s (C.id v))).symm

theorem B_failure_of_notFaithful {C D : SmallCat} (G : PshFunctor C D) (h : ¬ G.Faithful) :
    Nonempty (CarrOb G) :=
  Classical.byContradiction fun hne => h (fun {X Y} g1 g2 heq => by
    have hiso : (realUnit G (yoneda C Y)).IsIso :=
      Classical.byContradiction fun hn => hne ⟨⟨(Y, false), hn⟩⟩
    apply (hiso X).1
    show (realUnit G (yoneda C Y)).app X g1 = (realUnit G (yoneda C Y)).app X g2
    rw [B_realUnit_eq, B_realUnit_eq, heq])

def B_GPsh {C D : SmallCat} (F : PshFunctor C D) : FreeExtOb F → Presheaf C
  | .inl X => yoneda C X
  | .inr A => carrPsh F A

def B_GGen {C D : SmallCat} (F : PshFunctor C D) :
    ∀ {X Y : FreeExtOb F}, FreeExtGen F X Y → NatTrans (B_GPsh F X) (B_GPsh F Y)
  | _, _, .ofBase f => yonedaMap C f
  | _, _, .ofCarr α => α
  | _, _, .anchorK v _ => kernelProj1 F v
  | _, _, .anchorQ v _ => imageQuot F v

def B_GPath {C D : SmallCat} (F : PshFunctor C D) :
    ∀ {X Y : FreeExtOb F}, FreeExtPath F X Y → NatTrans (B_GPsh F X) (B_GPsh F Y)
  | _, _, .nil X => NatTrans.id (B_GPsh F X)
  | _, _, .cons e p => NatTrans.comp (B_GGen F e) (B_GPath F p)

theorem B_GAppend {C D : SmallCat} (F : PshFunctor C D) {X Y Z : FreeExtOb F}
    (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z) :
    B_GPath F (p.append q) = NatTrans.comp (B_GPath F p) (B_GPath F q) :=
  FreeExtPath.rec
    (motive := fun _ Y p => ∀ (Z : FreeExtOb F) (q : FreeExtPath F Y Z),
      B_GPath F (p.append q) = NatTrans.comp (B_GPath F p) (B_GPath F q))
    (fun _ _ _ => rfl)
    (fun e _ ih Z q => congrArg (NatTrans.comp (B_GGen F e)) (ih Z q))
    p _ q

theorem B_GRel {C D : SmallCat} (F : PshFunctor C D) {X Y : FreeExtOb F}
    {p1 p2 : FreeExtPath F X Y} (h : FreeExtRel F p1 p2) : B_GPath F p1 = B_GPath F p2 :=
  FreeExtRel.rec
    (motive := fun {_ _} p1 p2 _ => B_GPath F p1 = B_GPath F p2)
    (fun _ => B_ntExt fun _ g => C.comp_id g)
    (fun f g => B_ntExt fun _ h => (C.assoc h f g).symm)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun p _ _ _ ih =>
      Eq.trans (B_GAppend F p _)
        (Eq.trans (congrArg (NatTrans.comp (B_GPath F p)) ih) (B_GAppend F p _).symm))
    (fun q _ ih =>
      Eq.trans (B_GAppend F _ q)
        (Eq.trans (congrArg (fun α => NatTrans.comp α (B_GPath F q)) ih) (B_GAppend F _ q).symm))
    h

noncomputable def B_GHom {C D : SmallCat} (F : PshFunctor C D) {X Y : FreeExtOb F}
    (m : (FreeExtCat F).Hom X Y) : NatTrans (B_GPsh F X) (B_GPsh F Y) :=
  Quot.lift (B_GPath F) (fun _ _ h => B_GRel F h) m

theorem B_GHom_comp {C D : SmallCat} (F : PshFunctor C D) {X Y Z : FreeExtOb F}
    (a : (FreeExtCat F).Hom X Y) (b : (FreeExtCat F).Hom Y Z) :
    B_GHom F ((FreeExtCat F).comp a b) = NatTrans.comp (B_GHom F a) (B_GHom F b) := by
  induction a using Quot.ind with
  | mk p =>
    induction b using Quot.ind with
    | mk q => exact B_GAppend F p q

theorem B_part2 : ∀ (C D : SmallCat) (F : PshFunctor C D),
      (promote F).Faithful ∧
      (∀ (X Y : C.Obj) (f : C.Hom X Y),
        (∃ g : (FreeExtCat F).Hom (Sum.inl Y) (Sum.inl X),
          (FreeExtCat F).comp ((promote F).map f) g = (FreeExtCat F).id (Sum.inl X) ∧
          (FreeExtCat F).comp g ((promote F).map f) = (FreeExtCat F).id (Sum.inl Y)) →
        ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y) ∧
      (∀ X Y : C.Obj,
        Nonempty ((FreeExtCat F).Hom (Sum.inl X) (Sum.inl Y)) ↔ Nonempty (C.Hom X Y)) ∧
      (∀ X : C.Obj, (extendFunctor F).obj (Sum.inl X) = F.obj X) ∧
      (∀ {X Y : C.Obj} (f : C.Hom X Y),
        ((extendFunctor F).map ((promote F).map f)).app = (F.map f).app) := by
  intro C D F
  refine ⟨?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro X Y f g h
    have e := congrArg (fun (m : (FreeExtCat F).Hom (Sum.inl X) (Sum.inl Y)) => (B_GHom F m).app X (C.id X)) h
    have e2 : C.comp (C.id X) f = C.comp (C.id X) g := e
    rwa [C.id_comp, C.id_comp] at e2
  · intro X Y f ⟨g, hg1, hg2⟩
    refine ⟨(B_GHom F g).app Y (C.id Y), ?_, ?_⟩
    · have e := congrArg (fun (m : (FreeExtCat F).Hom (Sum.inl X) (Sum.inl X)) => (B_GHom F m).app X (C.id X)) hg1
      have e2 : (B_GHom F ((FreeExtCat F).comp ((promote F).map f) g)).app X (C.id X) = C.id X := e
      have key := B_GHom_comp F (X := Sum.inl X) (Y := Sum.inl Y) (Z := Sum.inl X) ((promote F).map f) g
      have e3 : (B_GHom F g).app X (C.comp (C.id X) f) = C.id X :=
        (congrArg (fun (N : NatTrans (B_GPsh F (Sum.inl X)) (B_GPsh F (Sum.inl X))) => N.app X (C.id X)) key).symm.trans e2
      have nat : C.comp f ((B_GHom F g).app Y (C.id Y)) = (B_GHom F g).app X (C.comp f (C.id Y)) :=
        (B_GHom F g).naturality f (C.id Y)
      rw [C.comp_id] at nat
      rw [C.id_comp] at e3
      rw [nat, e3]
    · have e := congrArg (fun (m : (FreeExtCat F).Hom (Sum.inl Y) (Sum.inl Y)) => (B_GHom F m).app Y (C.id Y)) hg2
      have e2 : (B_GHom F ((FreeExtCat F).comp g ((promote F).map f))).app Y (C.id Y) = C.id Y := e
      have key := B_GHom_comp F (X := Sum.inl Y) (Y := Sum.inl X) (Z := Sum.inl Y) g ((promote F).map f)
      exact (congrArg (fun (N : NatTrans (B_GPsh F (Sum.inl Y)) (B_GPsh F (Sum.inl Y))) => N.app Y (C.id Y)) key).symm.trans e2
  · intro X Y
    exact ⟨fun ⟨g⟩ => ⟨(B_GHom F g).app X (C.id X)⟩, fun ⟨f⟩ => ⟨(promote F).map f⟩⟩

noncomputable def B_gcnt {C D : SmallCat} {F : PshFunctor C D} {X Y : FreeExtOb F}
    (e : FreeExtGen F X Y) : Nat :=
  FreeExtGen.rec (motive := fun _ _ _ => Nat) (fun _ => 0) (fun _ => 0) (fun _ _ => 1) (fun _ _ => 1) e

noncomputable def B_cnt {C D : SmallCat} {F : PshFunctor C D} {X Y : FreeExtOb F}
    (p : FreeExtPath F X Y) : Nat :=
  FreeExtPath.rec (motive := fun _ _ _ => Nat) (fun _ => 0) (fun e _ ih => B_gcnt e + ih) p

theorem B_cntAppend {C D : SmallCat} {F : PshFunctor C D} {X Y Z : FreeExtOb F}
    (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z) :
    B_cnt (p.append q) = B_cnt p + B_cnt q :=
  FreeExtPath.rec
    (motive := fun _ Y p => ∀ (Z : FreeExtOb F) (q : FreeExtPath F Y Z),
      B_cnt (p.append q) = B_cnt p + B_cnt q)
    (fun _ _ q => (Nat.zero_add (B_cnt q)).symm)
    (fun e p ih Z q => by
      show B_gcnt e + B_cnt (p.append q) = B_gcnt e + B_cnt p + B_cnt q
      rw [ih Z q, Nat.add_assoc])
    p _ q

theorem B_cntRel {C D : SmallCat} {F : PshFunctor C D} {X Y : FreeExtOb F}
    {p1 p2 : FreeExtPath F X Y} (h : FreeExtRel F p1 p2) : B_cnt p1 = B_cnt p2 :=
  FreeExtRel.rec
    (motive := fun {_ _} p1 p2 _ => B_cnt p1 = B_cnt p2)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun p _ _ _ ih => by rw [B_cntAppend, B_cntAppend, ih])
    (fun q _ ih => by rw [B_cntAppend, B_cntAppend, ih])
    h

def B_A {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hv : IsFailureLocus F v) : CarrOb F :=
  ⟨(v, false), hv⟩

def B_B {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hv : IsFailureLocus F v) : CarrOb F :=
  ⟨(v, true), hv⟩

def B_p1 {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hv : IsFailureLocus F v) :
    FreeExtPath F (Sum.inr (B_A F v hv)) (Sum.inr (B_B F v hv)) :=
  .cons (.anchorK v hv) (.cons (.anchorQ v hv) (.nil _))

def B_p2 {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hv : IsFailureLocus F v) :
    FreeExtPath F (Sum.inr (B_A F v hv)) (Sum.inr (B_B F v hv)) :=
  .cons (.ofCarr (NatTrans.comp (kernelProj1 F v) (imageQuot F v) :
    (CarrCat F).Hom (B_A F v hv) (B_B F v hv))) (.nil _)

theorem B_cnt_p1 {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hv : IsFailureLocus F v) :
    B_cnt (B_p1 F v hv) = 2 := rfl

theorem B_cnt_p2 {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hv : IsFailureLocus F v) :
    B_cnt (B_p2 F v hv) = 0 := rfl

theorem B_notFaithful {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hv : IsFailureLocus F v) :
    ¬ (extendFunctor F).Faithful := by
  intro hf
  have heq : (extendFunctor F).map
        (Quot.mk _ (B_p1 F v hv) : (FreeExtCat F).Hom (Sum.inr (B_A F v hv)) (Sum.inr (B_B F v hv))) =
      (extendFunctor F).map
        (Quot.mk _ (B_p2 F v hv) : (FreeExtCat F).Hom (Sum.inr (B_A F v hv)) (Sum.inr (B_B F v hv))) := by
    change extendPath F (B_p1 F v hv) = extendPath F (B_p2 F v hv)
    apply B_ntExt
    intro d x
    induction x using Quot.ind with
    | mk q =>
      obtain ⟨c, s, ⟨⟨a1, a2⟩, ha⟩⟩ := q
      exact (Quot.sound (RealRel.step (F := F) (P := ImagePsh F v) (d := d) a1 s
          (Quot.mk (ImageRel F v v) (C.id v)))).trans
        (congrArg (fun t => Quot.mk (RealRel F (ImagePsh F v) d) ⟨c, s, Quot.mk (ImageRel F v c) t⟩)
          (C.comp_id a1))
  have h3 : B_cnt (B_p1 F v hv) = B_cnt (B_p2 F v hv) :=
    congrArg (Quot.lift (fun p => B_cnt p) (fun _ _ h => B_cntRel h)) (hf heq)
  rw [B_cnt_p1, B_cnt_p2] at h3
  exact absurd h3 (by decide)

theorem B_part3 : ∀ (C0 D : SmallCat) (F0 : CatFunctor C0 D),
      (¬ Nonempty (CarrOb (towerFunc F0 0)) ↔ F0.FullyFaithful) ∧
      (¬ F0.FullyFaithful →
        ¬ (towerFunc F0 1).Faithful ∧ ∀ n : Nat, Nonempty (CarrOb (towerFunc F0 n))) ∧
      ((∃ n : Nat, ¬ Nonempty (CarrOb (towerFunc F0 n))) ↔ F0.FullyFaithful) := by
  intro C0 D F0
  have h0 : ¬ Nonempty (CarrOb (towerFunc F0 0)) ↔ F0.FullyFaithful := B_carr0 F0
  have hall : ¬ F0.FullyFaithful → ∀ n, Nonempty (CarrOb (towerFunc F0 n)) := by
    intro hnf n
    induction n with
    | zero => exact Classical.byContradiction fun h => hnf (h0.1 h)
    | succ n ih =>
      obtain ⟨A⟩ := ih
      exact B_failure_of_notFaithful (towerFunc F0 (n + 1)) (B_notFaithful (towerFunc F0 n) A.1.1 A.2)
  have h3c : (∃ n : Nat, ¬ Nonempty (CarrOb (towerFunc F0 n))) → F0.FullyFaithful := by
    intro hx
    obtain ⟨n, hn⟩ := hx
    apply Classical.byContradiction
    intro hnf
    exact hn (hall hnf n)
  refine ⟨h0, fun hnf => ⟨?_, hall hnf⟩, ⟨h3c, fun hff => ⟨0, h0.2 hff⟩⟩⟩
  obtain ⟨A⟩ := hall hnf 0
  exact B_notFaithful (towerFunc F0 0) A.1.1 A.2

end OMA.AuxB

theorem OMA.solution : type_of% @OMA.S_mo_511568.main :=
  ⟨OMA.AuxA.A_part1, OMA.AuxB.B_part2, OMA.AuxB.B_part3, OMA.AuxA.A_part4⟩
