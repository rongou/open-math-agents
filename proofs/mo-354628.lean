import OMAStatements.S_mo_354628
import Mathlib.Tactic

open OMA.S_mo_354628

namespace OMA.P_mo_354628

lemma counit_nat {C D} {L : Functor C D} {R : Functor D C} (a : Adjunction L R)
    {x y} (f : D.Hom x y) : D.comp (L.map (R.map f)) (a.counit y) = D.comp (a.counit x) f := by
  apply (a.homEquiv (R.obj x) y).injective
  rw [a.nat_left, a.nat_right]
  simp only [Adjunction.counit, Equiv.apply_symm_apply, C.comp_id, C.id_comp]

lemma inv_nat {C D} {F G : Functor C D} (n : NatIso F G) {x y} (f : C.Hom x y) :
    D.comp (G.map f) (n.inv y) = D.comp (n.inv x) (F.map f) := by
  calc
    _ = D.comp (D.comp (n.inv x) (n.hom x)) (D.comp (G.map f) (n.inv y)) := by rw [n.inv_hom, D.id_comp]
    _ = _ := by rw [D.comp_assoc, ← D.comp_assoc (n.hom x), ← n.naturality, D.comp_assoc, n.hom_inv, D.comp_id]

lemma mate_nat {HX HY SX SY} (sq : DirectImageSuspensionSquare HX HY SX SY)
    {E E'} (g : HY.Hom E E') :
    SX.comp (sq.suspX.map (sq.fPushH.map g)) (directImageMate sq E') =
    SX.comp (directImageMate sq E) (sq.fPushS.map (sq.suspY.map g)) := by
  unfold directImageMate
  rw [← sq.adjS.nat_left, ← sq.adjS.nat_right]
  congr 1
  erw [SY.comp_assoc, ← SY.comp_assoc (sq.fPullS.map (sq.suspX.map (sq.fPushH.map g)))]
  change SY.comp (SY.comp ((sq.suspX.comp sq.fPullS).map (sq.fPushH.map g)) _) _ = _
  erw [inv_nat, SY.comp_assoc]
  change SY.comp _ (SY.comp (sq.suspY.map (sq.fPullH.map (sq.fPushH.map g))) _) = _
  erw [← sq.suspY.map_comp, counit_nat, sq.suspY.map_comp]
  rfl

lemma isoCompAux {C : Cat} {x y z : C.Obj} {f : C.Hom x y} {g : C.Hom y z} (hf : IsIso f) (hg : IsIso g) : IsIso (C.comp f g) := by
  obtain ⟨u, hu, hu'⟩ := hf
  obtain ⟨v, hv, hv'⟩ := hg
  refine ⟨C.comp v u, ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g, hv, C.id_comp, hu]
  · rw [C.comp_assoc, ← C.comp_assoc u, hu', C.id_comp, hv']

lemma iso_map {C D : Cat} (F : Functor C D) {x y : C.Obj} {f : C.Hom x y} (hf : IsIso f) : IsIso (F.map f) := by
  obtain ⟨g, h, h'⟩ := hf
  exact ⟨F.map g, by rw [← F.map_comp, h, F.map_id], by rw [← F.map_comp, h', F.map_id]⟩

lemma mate_iso {HX HY SX SY} (sq : DirectImageSuspensionSquare HX HY SX SY)
    (h : IsAdjointEquiv sq.adjH) (s : IsAdjointEquiv sq.adjS) (E : HY.Obj) : IsIso (directImageMate sq E) := by
  have eq {x y} (f : SY.Hom (sq.fPullS.obj x) y) :
      sq.adjS.homEquiv x y f = SX.comp (sq.adjS.unit x) (sq.fPushS.map f) := by
    rw [Adjunction.unit, ← sq.adjS.nat_right, SY.id_comp]
  unfold directImageMate
  rw [eq]
  exact isoCompAux (s.1 _) (iso_map _ (isoCompAux ⟨_, sq.pullComm.inv_hom _, sq.pullComm.hom_inv _⟩ (iso_map _ (h.2 E))))

-- Adjunction for each of the two diagonal functors.
def ptdAdj : Adjunction (diagFunctor PtdSetCat) ptdProdFunctor where
  homEquiv A p :=
    { toFun := fun f => ⟨fun a => (f.1.val a, f.2.val a), Prod.ext f.1.property f.2.property⟩
      invFun := fun f => (⟨fun a => (f.val a).1, congrArg Prod.fst f.property⟩, ⟨fun a => (f.val a).2, congrArg Prod.snd f.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat_left := fun _ _ => rfl
  nat_right := fun _ _ => rfl

def supPair {A B C : CompleteSupLat} (f : SupLatHom A B) (g : SupLatHom A C) :
    SupLatHom A (supLatProdFunctor.obj (B,C)) :=
  ⟨fun a => (f.val a, g.val a), fun P => by
    apply Prod.ext
    · change f.val (A.sup P) = B.sup (fun y => ∃ z x, P x ∧ (f.val x,g.val x) = (y,z))
      rw [f.property]
      congr 1; funext y; apply propext; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨g.val x, x, hx, rfl⟩
      · rintro ⟨z, x, hx, he⟩; exact ⟨x, hx, congrArg Prod.fst he⟩
    · change g.val (A.sup P) = C.sup (fun y => ∃ z x, P x ∧ (f.val x,g.val x) = (z,y))
      rw [g.property]
      congr 1; funext y; apply propext; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨f.val x, x, hx, rfl⟩
      · rintro ⟨z, x, hx, he⟩; exact ⟨x, hx, congrArg Prod.snd he⟩⟩

def supFst {A B C : CompleteSupLat} (f : SupLatHom A (supLatProdFunctor.obj (B,C))) : SupLatHom A B :=
  ⟨fun a => (f.val a).1, fun P => by
    change (f.val (A.sup P)).1 = B.sup (fun y => ∃ x, P x ∧ (f.val x).1 = y)
    rw [f.property]
    change B.sup (fun y => ∃ z x, P x ∧ f.val x = (y,z)) = _
    congr 1; funext y; apply propext; constructor
    · rintro ⟨z, x, hx, he⟩; exact ⟨x, hx, congrArg Prod.fst he⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨(f.val x).2, x, hx, rfl⟩⟩

def supSnd {A B C : CompleteSupLat} (f : SupLatHom A (supLatProdFunctor.obj (B,C))) : SupLatHom A C :=
  ⟨fun a => (f.val a).2, fun P => by
    change (f.val (A.sup P)).2 = C.sup (fun y => ∃ x, P x ∧ (f.val x).2 = y)
    rw [f.property]
    change C.sup (fun y => ∃ z x, P x ∧ f.val x = (z,y)) = _
    congr 1; funext y; apply propext; constructor
    · rintro ⟨z, x, hx, he⟩; exact ⟨x, hx, congrArg Prod.snd he⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨(f.val x).1, x, hx, rfl⟩⟩

def supAdj : Adjunction (diagFunctor SupLatCat) supLatProdFunctor where
  homEquiv A p :=
    { toFun := fun f => supPair f.1 f.2
      invFun := fun f => (supFst f, supSnd f)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat_left := fun _ _ => rfl
  nat_right := fun _ _ => rfl

def powMap {A B : PtdSet} (f : PtdHom A B) : SupLatHom (powPtdObj A) (powPtdObj B) :=
  ⟨fun S => ⟨fun b => ∃ a, S.val a ∧ f.val a = b, ⟨A.pt, S.property, f.property⟩⟩, fun P => by
    apply Subtype.ext; funext b; apply propext
    change (∃ a, (a = A.pt ∨ ∃ S, P S ∧ S.val a) ∧ f.val a = b) ↔
      (b = B.pt ∨ ∃ T, (∃ S, P S ∧ (⟨fun b => ∃ a, S.val a ∧ f.val a = b, _⟩ : (powPtdObj B).ty) = T) ∧ T.val b)
    constructor
    · rintro ⟨a, rfl | ⟨S, hS, ha⟩, rfl⟩
      · exact Or.inl f.property
      · exact Or.inr ⟨_, ⟨S, hS, rfl⟩, a, ha, rfl⟩
    · rintro (rfl | ⟨T, ⟨S, hS, rfl⟩, a, ha, rfl⟩)
      · exact ⟨A.pt, Or.inl rfl, f.property⟩
      · exact ⟨a, Or.inr ⟨S, hS, ha⟩, rfl⟩⟩

def susp : Functor PtdSetCat SupLatCat where
  obj := powPtdObj
  map := powMap
  map_id := fun A => by
    apply Subtype.ext; funext S; apply Subtype.ext; funext a; apply propext
    change (∃ x, S.val x ∧ x = a) ↔ S.val a
    simp
  map_comp := fun f g => by
    apply Subtype.ext; funext S; apply Subtype.ext; funext b; apply propext
    change (∃ x, S.val x ∧ g.val (f.val x) = b) ↔ (∃ y, (∃ x, S.val x ∧ f.val x = y) ∧ g.val y = b)
    aesop

lemma bot_le (L : CompleteSupLat) (x : L.ty) : L.le L.bot x := L.sup_le _ _ (by simp)

lemma map_bot {L M : CompleteSupLat} (f : SupLatHom L M) : f.val L.bot = M.bot := by
  unfold CompleteSupLat.bot
  rw [f.property]; congr 1; funext y; simp

def loop : Functor SupLatCat PtdSetCat where
  obj := fun L => ⟨L.ty, L.bot⟩
  map := fun f => ⟨f.val, map_bot f⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def gen (A : PtdSet) (a : A.ty) : (powPtdObj A).ty := ⟨fun b => b = A.pt ∨ b = a, Or.inl rfl⟩

lemma gen_pt (A : PtdSet) : gen A A.pt = (powPtdObj A).bot := by
  apply Subtype.ext; funext b; simp [gen, CompleteSupLat.bot, powPtdObj]

lemma sup_gen (A : PtdSet) (S : (powPtdObj A).ty) :
    (powPtdObj A).sup (fun T => ∃ a, S.val a ∧ gen A a = T) = S := by
  apply Subtype.ext; funext b; apply propext
  change (b = A.pt ∨ ∃ T, (∃ a, S.val a ∧ gen A a = T) ∧ T.val b) ↔ S.val b
  constructor
  · rintro (rfl | ⟨T, ⟨a, ha, rfl⟩, hb⟩)
    · exact S.property
    · rcases hb with rfl | rfl
      · exact S.property
      · exact ha
  · intro hb; exact Or.inr ⟨gen A b, ⟨b, hb, rfl⟩, Or.inr rfl⟩

def extend {A : PtdSet} {L : CompleteSupLat} (f : PtdHom A (loop.obj L)) : SupLatHom (powPtdObj A) L :=
  ⟨fun S => L.sup (fun y => ∃ a, S.val a ∧ f.val a = y), fun P => by
    apply L.le_antisymm
    · apply L.sup_le; rintro y ⟨a, ha, rfl⟩
      rcases ha with rfl | ⟨S, hS, ha⟩
      · rw [f.property]; exact bot_le L _
      · exact L.le_trans (L.le_sup _ _ ⟨a, ha, rfl⟩) (L.le_sup _ _ ⟨S, hS, rfl⟩)
    · apply L.sup_le; rintro y ⟨S, hS, rfl⟩
      apply L.sup_le; rintro y ⟨a, ha, rfl⟩
      exact L.le_sup _ _ ⟨a, Or.inr ⟨S, hS, ha⟩, rfl⟩⟩

lemma extend_gen {A : PtdSet} {L : CompleteSupLat} (f : PtdHom A (loop.obj L)) (a : A.ty) :
    (extend f).val (gen A a) = f.val a := by
  apply L.le_antisymm
  · apply L.sup_le; rintro y ⟨b, hb, rfl⟩
    rcases hb with rfl | rfl
    · rw [f.property]; exact bot_le L _
    · exact L.le_refl _
  · exact L.le_sup _ _ ⟨a, Or.inr rfl, rfl⟩

lemma powMap_gen {A B : PtdSet} (f : PtdHom A B) (a : A.ty) :
    (powMap f).val (gen A a) = gen B (f.val a) := by
  apply Subtype.ext; funext b; apply propext
  change (∃ x, (x = A.pt ∨ x = a) ∧ f.val x = b) ↔ (b = B.pt ∨ b = f.val a)
  constructor
  · rintro ⟨x, rfl | rfl, rfl⟩
    · exact Or.inl f.property
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, f.property⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

def suspAdj : Adjunction susp loop where
  homEquiv A L :=
    { toFun := fun f => ⟨fun a => f.val (gen A a), by change f.val (gen A A.pt) = L.bot; erw [gen_pt, map_bot]⟩
      invFun := extend
      left_inv := fun f => by
        apply Subtype.ext; funext S
        change L.sup (fun y => ∃ a, S.val a ∧ f.val (gen A a) = y) = f.val S
        conv_rhs => rw [← sup_gen A S]; erw [f.property]
        congr 1; funext y; apply propext; constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨gen A a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨T, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      right_inv := fun f => by apply Subtype.ext; funext a; exact extend_gen f a }
  nat_left := fun f g => by
    apply Subtype.ext; funext a
    change g.val ((powMap f).val (gen _ a)) = g.val (gen _ (f.val a))
    erw [powMap_gen]
  nat_right := fun _ _ => rfl

def prodAdj {C D : Cat} {L : Functor C D} {R : Functor D C} (a : Adjunction L R) :
    Adjunction (prodFunctor L) (prodFunctor R) where
  homEquiv x y :=
    { toFun := fun f => (a.homEquiv x.1 y.1 f.1, a.homEquiv x.2 y.2 f.2)
      invFun := fun f => ((a.homEquiv x.1 y.1).symm f.1, (a.homEquiv x.2 y.2).symm f.2)
      left_inv := fun f => Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
      right_inv := fun f => Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _) }
  nat_left := fun f g => Prod.ext (a.nat_left f.1 g.1) (a.nat_left f.2 g.2)
  nat_right := fun g h => Prod.ext (a.nat_right g.1 h.1) (a.nat_right g.2 h.2)

def square : DirectImageSuspensionSquare PtdSetCat (ProdCat PtdSetCat) SupLatCat (ProdCat SupLatCat) where
  fPullH := diagFunctor _
  fPushH := ptdProdFunctor
  adjH := ptdAdj
  fPullS := diagFunctor _
  fPushS := supLatProdFunctor
  adjS := supAdj
  suspX := susp
  loopX := loop
  adjX := suspAdj
  suspY := prodFunctor susp
  loopY := prodFunctor loop
  adjY := prodAdj suspAdj
  pullComm :=
    { hom := fun x => (SupLatCat.id (susp.obj x), SupLatCat.id (susp.obj x))
      inv := fun x => (SupLatCat.id (susp.obj x), SupLatCat.id (susp.obj x))
      hom_inv := fun _ => rfl
      inv_hom := fun _ => rfl
      naturality := fun _ => rfl }

lemma mate_val (A B : PtdSet) (S : (powPtdObj (ptdProdFunctor.obj (A,B))).ty) :
    (directImageMate square (A,B)).val S =
      (⟨fun a => ∃ b, S.val (a,b), ⟨B.pt, S.property⟩⟩, ⟨fun b => ∃ a, S.val (a,b), ⟨A.pt, S.property⟩⟩) := by
  apply Prod.ext <;> apply Subtype.ext <;> funext x <;> apply propext
  · change (∃ p, S.val p ∧ p.1 = x) ↔ _
    constructor
    · rintro ⟨⟨a,b⟩, h, rfl⟩; exact ⟨b,h⟩
    · rintro ⟨b,h⟩; exact ⟨(x,b),h,rfl⟩
  · change (∃ p, S.val p ∧ p.2 = x) ↔ _
    constructor
    · rintro ⟨⟨a,b⟩, h, rfl⟩; exact ⟨a,h⟩
    · rintro ⟨a,h⟩; exact ⟨(a,x),h,rfl⟩

def liftUnit (A : PtdSet) : SupLatHom (supLatProdFunctor.obj (powPtdObj A, powPtdObj PtdUnit)) (powPtdObj (ptdProdFunctor.obj (A,PtdUnit))) :=
  ⟨fun p => ⟨fun ab => p.1.val ab.1, p.1.property⟩, fun P => by
    apply Subtype.ext; funext ab; apply propext
    change (ab.1 = A.pt ∨ ∃ T, (∃ U, P (T,U)) ∧ T.val ab.1) ↔
      (ab = (A.pt, ()) ∨ ∃ T, (∃ p, P p ∧ (⟨fun ab => p.1.val ab.1, _⟩ : (powPtdObj (ptdProdFunctor.obj (A,PtdUnit))).ty) = T) ∧ T.val ab)
    rcases ab with ⟨a, b⟩; cases b
    constructor
    · rintro (rfl | ⟨T, ⟨U,h⟩, ha⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, ⟨(T,U),h,rfl⟩, ha⟩
    · rintro (h | ⟨T, ⟨p,h,rfl⟩, ha⟩)
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr ⟨p.1, ⟨p.2,h⟩, ha⟩⟩

lemma pos (A : PtdSet) : IsIso (directImageMate square (A,PtdUnit)) := by
  refine ⟨liftUnit A, ?_, ?_⟩
  · apply Subtype.ext; funext S
    change (liftUnit A).val ((directImageMate square (A,PtdUnit)).val S) = S
    erw [mate_val]; apply Subtype.ext; funext ab; apply propext
    change (∃ b : Unit, S.val (ab.1,b)) ↔ S.val ab
    rcases ab with ⟨a,b⟩; cases b
    exact ⟨fun ⟨b,h⟩ => by cases b; exact h, fun h => ⟨(),h⟩⟩
  · apply Subtype.ext; funext p
    change (directImageMate square (A,PtdUnit)).val ((liftUnit A).val p) = p
    erw [mate_val]; apply Prod.ext <;> apply Subtype.ext <;> funext a <;> apply propext
    · change (∃ b : Unit, p.1.val a) ↔ p.1.val a
      simp
    · change (∃ a, p.1.val a) ↔ p.2.val a
      cases a; exact ⟨fun _ => p.2.property, fun _ => ⟨A.pt,p.1.property⟩⟩

lemma neg : ¬ IsIso (directImageMate square (PtdS0,PtdS0)) := by
  rintro ⟨inv, h, _⟩
  let S : (powPtdObj (ptdProdFunctor.obj (PtdS0,PtdS0))).ty := ⟨fun p => p.1 = p.2, rfl⟩
  let T : (powPtdObj (ptdProdFunctor.obj (PtdS0,PtdS0))).ty := ⟨fun _ => True, trivial⟩
  have he : (directImageMate square (PtdS0,PtdS0)).val S = (directImageMate square (PtdS0,PtdS0)).val T := by
    erw [mate_val, mate_val]
    apply Prod.ext <;> apply Subtype.ext <;> funext a <;> apply propext
    · exact ⟨fun _ => ⟨a, trivial⟩, fun _ => ⟨a,rfl⟩⟩
    · exact ⟨fun _ => ⟨a, trivial⟩, fun _ => ⟨a,rfl⟩⟩
  have hi (U : (powPtdObj (ptdProdFunctor.obj (PtdS0,PtdS0))).ty) : inv.val ((directImageMate square (PtdS0,PtdS0)).val U) = U := congrFun (congrArg Subtype.val h) U
  have e : S = T := by rw [← hi S, he, hi T]
  have bad : S.val (false,true) := e.symm ▸ (show T.val (false,true) from trivial)
  exact Bool.noConfusion bad

end OMA.P_mo_354628

open OMA.P_mo_354628

theorem OMA.solution : type_of% @OMA.S_mo_354628.main := by
  exact ⟨mate_nat, mate_iso, square, rfl, rfl, rfl, rfl, pos, neg⟩
