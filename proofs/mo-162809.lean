import OMAStatements.S_mo_162809
import Mathlib

namespace OMA.W2655

open OMA.S_mo_162809

abbrev Ob : Type := {S : Set ℕ // 0 ∈ S}
abbrev El (S : Ob) : Type := ↥S.1
def pt (S : Ob) : El S := ⟨0, S.2⟩

theorem exists_ob (α : Type) [Countable α] (a : α) :
    ∃ (S : Ob) (e : α ≃ El S), e a = pt S := by
  obtain ⟨ι, hι⟩ := exists_injective_nat α
  let j : α → ℕ := fun x => Equiv.swap (ι a) 0 (ι x)
  have hj : Function.Injective j := (Equiv.injective _).comp hι
  have hja : j a = 0 := Equiv.swap_apply_left _ _
  refine ⟨⟨Set.range j, ⟨a, hja⟩⟩, Equiv.ofInjective j hj, ?_⟩
  apply Subtype.ext
  exact hja

noncomputable def mkOb (α : Type) [Countable α] (a : α) : Ob := (exists_ob α a).choose
noncomputable def mkE (α : Type) [Countable α] (a : α) : α ≃ El (mkOb α a) :=
  (exists_ob α a).choose_spec.choose
theorem mkE_pt (α : Type) [Countable α] (a : α) : mkE α a a = pt (mkOb α a) :=
  (exists_ob α a).choose_spec.choose_spec

abbrev Cat : SmallCat where
  Obj := Ob
  Hom A B := {f : El A → El B // f (pt A) = pt B}
  id A := ⟨fun x => x, rfl⟩
  comp f g := ⟨fun x => g.1 (f.1 x), by
    show g.1 (f.1 (pt _)) = pt _
    rw [f.2, g.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Zo : Ob := ⟨{0}, rfl⟩

theorem el_zo (x : El Zo) : x = pt Zo := Subtype.ext x.2

def rel {Z X Y : Ob} (f : Cat.Hom Z X) (g : Cat.Hom Z Y) : El X ⊕ El Y → El X ⊕ El Y → Prop :=
  fun s t => ∃ z, s = Sum.inl (f.1 z) ∧ t = Sum.inr (g.1 z)

noncomputable def PO {Z X Y : Ob} (f : Cat.Hom Z X) (g : Cat.Hom Z Y) : Ob :=
  mkOb (Quot (rel f g)) (Quot.mk _ (Sum.inl (pt X)))

noncomputable def poE {Z X Y : Ob} (f : Cat.Hom Z X) (g : Cat.Hom Z Y) :
    Quot (rel f g) ≃ El (PO f g) := mkE _ _

noncomputable def poX {Z X Y : Ob} (f : Cat.Hom Z X) (g : Cat.Hom Z Y) : Cat.Hom X (PO f g) :=
  ⟨fun x => poE f g (Quot.mk _ (Sum.inl x)), mkE_pt _ _⟩

noncomputable def poY {Z X Y : Ob} (f : Cat.Hom Z X) (g : Cat.Hom Z Y) : Cat.Hom Y (PO f g) :=
  ⟨fun y => poE f g (Quot.mk _ (Sum.inr y)), by
    have h : Quot.mk (rel f g) (Sum.inr (pt Y)) = Quot.mk (rel f g) (Sum.inl (pt X)) :=
      (Quot.sound ⟨pt Z, congrArg Sum.inl f.2.symm, congrArg Sum.inr g.2.symm⟩).symm
    show poE f g (Quot.mk _ (Sum.inr (pt Y))) = _
    rw [h]
    exact mkE_pt _ _⟩

theorem po_isPushout {Z X Y : Ob} (f : Cat.Hom Z X) (g : Cat.Hom Z Y) :
    IsPushout Cat f g (poX f g) (poY f g) := by
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    funext z
    exact congrArg (poE f g) (Quot.sound ⟨z, rfl, rfl⟩)
  · intro Q u v hc
    have hc' : ∀ z, u.1 (f.1 z) = v.1 (g.1 z) := fun z => congrFun (congrArg Subtype.val hc) z
    let L : Quot (rel f g) → El Q := Quot.lift (Sum.elim u.1 v.1) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      exact hc' z)
    refine ⟨⟨fun p => L ((poE f g).symm p), ?_⟩, ?_, ?_, ?_⟩
    · have : (poE f g).symm (pt (PO f g)) = Quot.mk _ (Sum.inl (pt X)) := by
        rw [Equiv.symm_apply_eq]
        exact (mkE_pt _ _).symm
      show L ((poE f g).symm (pt (PO f g))) = pt Q
      rw [this]
      exact u.2
    · apply Subtype.ext
      funext x
      show L ((poE f g).symm (poE f g (Quot.mk _ (Sum.inl x)))) = u.1 x
      rw [Equiv.symm_apply_apply]
      rfl
    · apply Subtype.ext
      funext y
      show L ((poE f g).symm (poE f g (Quot.mk _ (Sum.inr y)))) = v.1 y
      rw [Equiv.symm_apply_apply]
      rfl
    · intro h' h1 h2
      apply Subtype.ext
      funext p
      obtain ⟨q, rfl⟩ := (poE f g).surjective p
      show h'.1 (poE f g q) = L ((poE f g).symm (poE f g q))
      rw [Equiv.symm_apply_apply]
      induction q using Quot.ind with
      | mk s =>
        cases s with
        | inl x => exact congrFun (congrArg Subtype.val h1) x
        | inr y => exact congrFun (congrArg Subtype.val h2) y

theorem po_cases {Z X Y : Ob} (f : Cat.Hom Z X) (g : Cat.Hom Z Y) (p : El (PO f g)) :
    (∃ x, p = (poX f g).1 x) ∨ ∃ y, p = (poY f g).1 y := by
  obtain ⟨q, rfl⟩ := (poE f g).surjective p
  induction q using Quot.ind with
  | mk s =>
    cases s with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩

noncomputable def WC : WaldhausenCat where
  cat := Cat
  zero := Zo
  toZero A := ⟨fun _ => pt Zo, rfl⟩
  fromZero A := ⟨fun _ => pt A, rfl⟩
  toZero_unique f := Subtype.ext (funext fun x => el_zo _)
  fromZero_unique f := Subtype.ext (funext fun x => by rw [el_zo x]; exact f.2)
  Cof _ := True
  Weq _ := True
  cof_of_iso _ := trivial
  cof_comp _ _ := trivial
  cof_fromZero _ := trivial
  weq_of_iso _ := trivial
  weq_comp _ _ := trivial
  pushout_exists f g _ := ⟨PO f g, poX f g, poY f g, po_isPushout f g, trivial⟩
  gluing := by intros; trivial

noncomputable abbrev TT (f : Arrow Cat) : Ob := mkOb (El f.src × El f.dst) (pt _, pt _)

noncomputable def eT (f : Arrow Cat) : El f.src × El f.dst ≃ El (TT f) := mkE _ _

theorem eT_pt (f : Arrow Cat) : eT f (pt _, pt _) = pt (TT f) := mkE_pt _ _

theorem eT_symm_pt (f : Arrow Cat) : (eT f).symm (pt (TT f)) = (pt _, pt _) := by
  rw [Equiv.symm_apply_eq]
  exact (eT_pt f).symm

noncomputable def tmap {f f' : Arrow Cat} (α : ArrowHom Cat f f') : Cat.Hom (TT f) (TT f') :=
  ⟨fun t => eT f' (α.srcMap.1 ((eT f).symm t).1, α.dstMap.1 ((eT f).symm t).2), by
    show eT f' (α.srcMap.1 ((eT f).symm (pt (TT f))).1, α.dstMap.1 ((eT f).symm (pt (TT f))).2) = pt (TT f')
    rw [eT_symm_pt]
    show eT f' (α.srcMap.1 (pt _), α.dstMap.1 (pt _)) = pt (TT f')
    rw [α.srcMap.2, α.dstMap.2, eT_pt]⟩

noncomputable def CD : CylinderData WC where
  T := TT
  TMap α := tmap α
  TMap_id f := Subtype.ext (funext fun t => by
    show eT f ((eT f).symm t) = t
    rw [Equiv.apply_symm_apply])
  TMap_comp α β := Subtype.ext (funext fun t => by
    show eT _ (β.srcMap.1 (α.srcMap.1 ((eT _).symm t).1), β.dstMap.1 (α.dstMap.1 ((eT _).symm t).2)) =
      eT _ (β.srcMap.1 ((eT _).symm (eT _ (α.srcMap.1 ((eT _).symm t).1, α.dstMap.1 ((eT _).symm t).2))).1,
        β.dstMap.1 ((eT _).symm (eT _ (α.srcMap.1 ((eT _).symm t).1, α.dstMap.1 ((eT _).symm t).2))).2)
    rw [Equiv.symm_apply_apply])
  j1 f := ⟨fun a => eT f (a, f.mor.1 a), (congrArg (fun z => eT f (pt _, z)) f.mor.2).trans (eT_pt f)⟩
  j2 f := ⟨fun b => eT f (pt _, b), eT_pt f⟩
  p f := ⟨fun t => ((eT f).symm t).2, congrArg Prod.snd (eT_symm_pt f)⟩
  p_j1 f := Subtype.ext (funext fun a => by
    show ((eT f).symm (eT f (a, f.mor.1 a))).2 = f.mor.1 a
    rw [Equiv.symm_apply_apply])
  p_j2 f := Subtype.ext (funext fun b => by
    show ((eT f).symm (eT f (pt _, b))).2 = b
    rw [Equiv.symm_apply_apply])
  j1_nat {f f'} α := Subtype.ext (funext fun a => by
    show eT f' (α.srcMap.1 a, f'.mor.1 (α.srcMap.1 a)) =
      eT f' (α.srcMap.1 ((eT f).symm (eT f (a, f.mor.1 a))).1,
        α.dstMap.1 ((eT f).symm (eT f (a, f.mor.1 a))).2)
    rw [Equiv.symm_apply_apply]
    have := congrFun (congrArg Subtype.val α.comm) a
    exact congrArg (fun z => eT f' (α.srcMap.1 a, z)) this.symm)
  j2_nat {f f'} α := Subtype.ext (funext fun b => by
    show eT f' (pt _, α.dstMap.1 b) =
      eT f' (α.srcMap.1 ((eT f).symm (eT f (pt _, b))).1,
        α.dstMap.1 ((eT f).symm (eT f (pt _, b))).2)
    rw [Equiv.symm_apply_apply]
    show eT f' (pt _, α.dstMap.1 b) = eT f' (α.srcMap.1 (pt _), α.dstMap.1 b)
    rw [α.srcMap.2])
  p_nat {f f'} α := Subtype.ext (funext fun t => by
    show ((eT f').symm (eT f' (α.srcMap.1 ((eT f).symm t).1, α.dstMap.1 ((eT f).symm t).2))).2 =
      α.dstMap.1 ((eT f).symm t).2
    rw [Equiv.symm_apply_apply])
  zero_iso A := Subtype.ext (funext fun t => by
    show eT _ (pt _, ((eT _).symm t).2) = t
    have h : (pt Zo, ((eT ⟨Zo, A, WC.fromZero A⟩).symm t).2) = (eT ⟨Zo, A, WC.fromZero A⟩).symm t :=
      Prod.ext (el_zo _).symm rfl
    exact (congrArg (eT _) h).trans (Equiv.apply_symm_apply _ _))

theorem weibel : IsWeibelCylinder WC CD := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> trivial

def X : Ob := ⟨{0, 1}, by simp⟩
def one : El X := ⟨1, by simp [X]⟩
theorem one_ne : one ≠ pt X := by
  intro h
  have := congrArg Subtype.val h
  simp [one, pt] at this

def z0 : Cat.Hom Zo X := ⟨fun _ => pt X, rfl⟩

theorem hom_from_Zo {R : Ob} (a b : Cat.Hom Zo R) : a = b :=
  Subtype.ext (funext fun t => by rw [el_zo t, a.2, b.2])

noncomputable abbrev PP : Ob := PO z0 z0
noncomputable abbrev iX : Cat.Hom X PP := poX z0 z0
noncomputable abbrev iY : Cat.Hom X PP := poY z0 z0

theorem po_disj (x y : El X) (h : iX.1 x = iY.1 y) : x = pt X := by
  obtain ⟨c, hc1, hc2, -⟩ := (po_isPushout z0 z0).2 (Cat.id X) (⟨fun _ => pt X, rfl⟩ : Cat.Hom X X)
    (hom_from_Zo _ _)
  have h1 : c.1 (iX.1 x) = x := congrFun (congrArg Subtype.val hc1) x
  have h2 : c.1 (iY.1 y) = pt X := congrFun (congrArg Subtype.val hc2) y
  rw [← h1, h, h2]

theorem po_disj' (x y : El X) (h : iX.1 x = iY.1 y) : y = pt X := by
  obtain ⟨c, hc1, hc2, -⟩ := (po_isPushout z0 z0).2 (⟨fun _ => pt X, rfl⟩ : Cat.Hom X X) (Cat.id X)
    (hom_from_Zo _ _)
  have h1 : c.1 (iX.1 x) = pt X := congrFun (congrArg Subtype.val hc1) x
  have h2 : c.1 (iY.1 y) = y := congrFun (congrArg Subtype.val hc2) y
  rw [← h2, ← h, h1]

def aZ : Arrow Cat := ⟨Zo, Zo, Cat.id Zo⟩
def aX : Arrow Cat := ⟨X, X, Cat.id X⟩
noncomputable def aP : Arrow Cat := ⟨PP, PP, Cat.id PP⟩
def αZX : ArrowHom Cat aZ aX := ⟨z0, z0, rfl⟩
noncomputable def γP : ArrowHom Cat aX aP := ⟨iX, iX, rfl⟩
noncomputable def δP : ArrowHom Cat aX aP := ⟨iY, iY, rfl⟩

theorem tz (t : El (TT aZ)) : t = pt _ := by
  rw [← Equiv.apply_symm_apply (eT aZ) t, ← eT_pt]
  exact congrArg (eT aZ) (Prod.ext (el_zo _) (el_zo _))

theorem hom_from_TZ {R : Ob} (a b : Cat.Hom (TT aZ) R) : a = b :=
  Subtype.ext (funext fun t => by rw [tz t, a.2, b.2])

theorem not_gunnar : ¬ IsGunnarCylinder WC CD := by
  intro hG
  obtain ⟨-, -, -, h4⟩ := hG
  obtain ⟨κ, hκ1, hκ2, -⟩ := (po_isPushout z0 z0).2 (CD.j1 aX) (CD.j2 aX) (hom_from_Zo _ _)
  have hrel : IsRelCylPushout WC CD αZX iX (⟨fun _ => pt PP, rfl⟩ : Cat.Hom (TT aZ) PP) iY := by
    refine ⟨hom_from_Zo _ _, hom_from_Zo _ _, ?_⟩
    intro R u w v _ _
    obtain ⟨h, h1, h2, hu⟩ := (po_isPushout z0 z0).2 u v (hom_from_Zo _ _)
    exact ⟨h, h1, hom_from_TZ _ _, h2, fun h' a _ b => hu h' a b⟩
  have hiso := @h4 aZ aX αZX PP iX (⟨fun _ => pt PP, rfl⟩ : Cat.Hom (TT aZ) PP) iY κ hrel hκ1
    (hom_from_TZ _ _) hκ2
  obtain ⟨g, -, hg2⟩ := hiso
  have e0 : κ.1 (g.1 (eT aX (one, pt X))) = eT aX (one, pt X) :=
    congrFun (congrArg Subtype.val hg2) _
  rcases po_cases z0 z0 (g.1 (eT aX (one, pt X))) with ⟨x, hx⟩ | ⟨y, hy⟩
  · rw [hx] at e0
    have h5 : eT aX (x, x) = eT aX (one, pt X) :=
      (congrFun (congrArg Subtype.val hκ1) x).symm.trans e0
    have h6 := (eT aX).injective h5
    exact one_ne ((congrArg Prod.fst h6).symm.trans (congrArg Prod.snd h6))
  · rw [hy] at e0
    have h5 : eT aX (pt X, y) = eT aX (one, pt X) :=
      (congrFun (congrArg Subtype.val hκ2) y).symm.trans e0
    have h6 := (eT aX).injective h5
    exact one_ne (congrArg Prod.fst h6).symm

theorem not_wald : ¬ IsWaldhausenCylinder WC CD := by
  classical
  intro hW
  obtain ⟨-, -, -, -, -, h6⟩ := hW
  have hpo : IsPushout Cat (tmap αZX) (tmap αZX) (tmap γP) (tmap δP) :=
    @h6 aZ aX aX aP αZX αZX γP δP trivial trivial (po_isPushout z0 z0) (po_isPushout z0 z0)
  have hne : iX.1 one ≠ pt PP := by
    intro h
    exact one_ne (po_disj one (pt X) (h.trans iY.2.symm))
  let h0 : Cat.Hom (TT aP) X := ⟨fun _ => pt X, rfl⟩
  let h1 : Cat.Hom (TT aP) X :=
    ⟨fun t => if (eT aP).symm t = (iX.1 one, iY.1 one) then one else pt X, by
      show (if (eT aP).symm (pt (TT aP)) = (iX.1 one, iY.1 one) then one else pt X) = pt X
      rw [if_neg]
      rw [eT_symm_pt]
      intro h
      exact hne (congrArg Prod.fst h).symm⟩
  obtain ⟨k, -, -, hu⟩ := hpo.2 (Cat.comp (tmap γP) h0) (Cat.comp (tmap δP) h0) (hom_from_TZ _ _)
  have e0 : h0 = k := hu h0 rfl rfl
  have e1 : h1 = k := by
    apply hu h1
    · apply Subtype.ext
      funext s
      show (if (eT aP).symm (eT aP (iX.1 ((eT aX).symm s).1, iX.1 ((eT aX).symm s).2)) =
        (iX.1 one, iY.1 one) then one else pt X) = pt X
      rw [Equiv.symm_apply_apply, if_neg]
      intro h
      exact one_ne (po_disj' _ _ (congrArg Prod.snd h))
    · apply Subtype.ext
      funext s
      show (if (eT aP).symm (eT aP (iY.1 ((eT aX).symm s).1, iY.1 ((eT aX).symm s).2)) =
        (iX.1 one, iY.1 one) then one else pt X) = pt X
      rw [Equiv.symm_apply_apply, if_neg]
      intro h
      exact one_ne (po_disj _ _ (congrArg Prod.fst h).symm)
  have e2 : h0.1 (eT aP (iX.1 one, iY.1 one)) = h1.1 (eT aP (iX.1 one, iY.1 one)) := by
    rw [e0, e1]
  have e3 : h1.1 (eT aP (iX.1 one, iY.1 one)) = one := by
    show (if (eT aP).symm (eT aP (iX.1 one, iY.1 one)) = (iX.1 one, iY.1 one) then one else pt X) = one
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  exact one_ne (e3.symm.trans e2.symm)

theorem part3 : ∃ (W : WaldhausenCat) (C : CylinderData W),
      IsWeibelCylinder W C ∧ ¬ IsGunnarCylinder W C ∧ ¬ IsWaldhausenCylinder W C :=
  ⟨WC, CD, weibel, not_gunnar, not_wald⟩

theorem part2 : ∀ (W : WaldhausenCat) (C : CylinderData W),
      IsWaldhausenCylinder W C → IsWeibelCylinder W C := by
  intro W C h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem reassoc (C : SmallCat) {A B B' D E : C.Obj} {x : C.Hom A B} {y : C.Hom B D}
    {z : C.Hom A B'} {w : C.Hom B' D} (h : C.comp x y = C.comp z w) (t : C.Hom D E) :
    C.comp x (C.comp y t) = C.comp z (C.comp w t) := by
  rw [← C.assoc, h, C.assoc]

theorem part1 : ∀ (W : WaldhausenCat) (C : CylinderData W),
      IsGunnarCylinder W C → IsWeibelCylinder W C := by
  intro W C hG
  obtain ⟨g1, g2, g3, g4⟩ := hG
  refine ⟨g1, g2, g3, ?_, ?_⟩
  · intro f f' α ha hb
    obtain ⟨S, inl, inr, hS, -⟩ := W.pushout_exists (W.fromZero f.src) (W.fromZero f.dst)
      (W.cof_fromZero f.src)
    obtain ⟨k, hk1, hk2, -⟩ := hS.2 (C.j1 f) (C.j2 f)
      ((W.fromZero_unique _).trans (W.fromZero_unique _).symm)
    obtain ⟨P1, d1, c1, hP1, hc1⟩ := W.pushout_exists α.srcMap inl ha
    obtain ⟨P2, d2, c2, hP2, hc2⟩ := W.pushout_exists α.dstMap (W.cat.comp inr c1) hb
    obtain ⟨Q, iX, iY, hQ, hiY⟩ := W.pushout_exists (W.cat.comp c1 c2) k (W.cof_comp hc1 hc2)
    have hrel : IsRelCylPushout W C α (W.cat.comp d1 (W.cat.comp c2 iX)) iY (W.cat.comp d2 iX) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [reassoc _ hP1.1, ← hk1, W.cat.assoc inl k iY, ← hQ.1]
        simp only [W.cat.assoc]
      · rw [reassoc _ hP2.1, ← hk2, W.cat.assoc inr k iY, ← hQ.1]
        simp only [W.cat.assoc]
      · intro R u w v hu hv
        obtain ⟨m1, hm1a, hm1b, hm1u⟩ := hP1.2 u (W.cat.comp k w) (by
          rw [hu, ← hk1, W.cat.assoc])
        obtain ⟨m2, hm2a, hm2b, hm2u⟩ := hP2.2 v m1 (by
          rw [hv, ← hk2]
          simp only [W.cat.assoc, hm1b])
        obtain ⟨h, hha, hhb, hhu⟩ := hQ.2 m2 w (by
          rw [W.cat.assoc, hm2b, hm1b])
        refine ⟨h, ?_, hhb, ?_, ?_⟩
        · simp only [W.cat.assoc]
          rw [hha, hm2b, hm1a]
        · rw [W.cat.assoc, hha, hm2a]
        · intro h' e1 e2 e3
          apply hhu h' ?_ e2
          apply hm2u
          · rw [← W.cat.assoc]
            exact e3
          · apply hm1u
            · simpa only [W.cat.assoc] using e1
            · rw [← e2, ← W.cat.assoc k, ← hQ.1]
              simp only [W.cat.assoc]
    obtain ⟨κ, hκ1, hκ2, hκ3, -⟩ := hrel.2.2 (C.j1 f') (C.TMap α) (C.j2 f') (C.j1_nat α) (C.j2_nat α)
    have hiso := g4 α _ _ _ κ hrel hκ1 hκ2 hκ3
    rw [← hκ2]
    exact W.cof_comp hiY (W.cof_of_iso hiso)
  · intro f f' α Q iA' iT iB' κ _ _ hrel e1 e2 e3
    exact W.cof_of_iso (g4 α iA' iT iB' κ hrel e1 e2 e3)

end OMA.W2655

theorem OMA.solution : type_of% @OMA.S_mo_162809.main :=
  ⟨OMA.W2655.part1, OMA.W2655.part2, OMA.W2655.part3⟩
