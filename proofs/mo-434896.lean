import OMAStatements.S_mo_434896
import Mathlib

open OMA.S_mo_434896

namespace OMA.P_mo_434896

theorem hom_ext {C : SmallCat} {X Y : Psh C} {f g : PshHom X Y}
    (h : ∀ c x, f.app c x = g.app c x) : f = g := by
  cases f; cases g; congr; funext c x; exact h c x

noncomputable def bijIso {C : SmallCat} {X Y : Psh C} (f : PshHom X Y)
    (h : ∀ c, Function.Bijective (f.app c)) : PshIso X Y where
  hom := f
  inv := {
    app := fun c => (Equiv.ofBijective (f.app c) (h c)).symm
    nat := by
      intro c d a y
      apply (h c).1
      exact (Equiv.ofBijective_apply_symm_apply (f.app c) (h c) (Y.map a y)).trans
        ((congrArg (Y.map a) (Equiv.ofBijective_apply_symm_apply (f.app d) (h d) y).symm).trans
          (f.nat a ((Equiv.ofBijective (f.app d) (h d)).symm y)).symm) }
  inv_hom := hom_ext fun c x => (Equiv.ofBijective (f.app c) (h c)).symm_apply_apply x
  hom_inv := hom_ext fun c y => (Equiv.ofBijective (f.app c) (h c)).apply_symm_apply y

theorem refl_app {C : SmallCat} {I : DirectedPoset} (D : DirDiag I C) (i : I.I)
    (c : C.Ob) (x : (D.obj i).obj c) : (D.map (I.refl i)).app c x = x :=
  congrArg (fun f => f.app c x) (D.map_refl i)

theorem trans_app {C : SmallCat} {I : DirectedPoset} (D : DirDiag I C)
    {i j k : I.I} (h : I.le i j) (l : I.le j k) (c : C.Ob) (x : (D.obj i).obj c) :
    (D.map (I.trans h l)).app c x = (D.map l).app c ((D.map h).app c x) :=
  congrArg (fun f => f.app c x) (D.map_trans h l)

theorem colim_exact {C : SmallCat} {I : DirectedPoset} (D : DirDiag I C) (c : C.Ob)
    {a b : Σ i : I.I, (D.obj i).obj c}
    (h : Quot.mk (DirColimRel D c) a = Quot.mk (DirColimRel D c) b) : DirColimRel D c a b := by
  let s : Setoid (Σ i : I.I, (D.obj i).obj c) := ⟨DirColimRel D c, {
    refl := fun a => ⟨a.1, I.refl _, I.refl _, rfl⟩
    symm := fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, e.symm⟩
    trans := by
      rintro a b d ⟨k, ha, hb, e⟩ ⟨l, hb', hd, e'⟩
      obtain ⟨m, hk, hl⟩ := I.directed k l
      refine ⟨m, I.trans ha hk, I.trans hd hl, ?_⟩
      exact (trans_app D ha hk c a.2).trans ((congrArg ((D.map hk).app c) e).trans
        ((trans_app D hb hk c b.2).symm.trans ((trans_app D hb' hl c b.2).trans
          ((congrArg ((D.map hl).app c) e').trans (trans_app D hd hl c d.2).symm)))) }⟩
  exact Quotient.exact (s := s) h

theorem commute (C : SmallCat) (I : DirectedPoset) : FilteredCommutesWithFinLim C I := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · let f : PshHom (dirColim (terminalDiag I C)) (pshTerminal C) := ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
    refine ⟨bijIso f fun c => ⟨?_, ?_⟩⟩
    · intro a b _
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      obtain ⟨k, ha, hb⟩ := I.directed a.1 b.1
      exact Quot.sound ⟨k, ha, hb, rfl⟩
    · intro x; exact ⟨Quot.mk _ ⟨Classical.choice I.nonempty, PUnit.unit⟩, by cases x; rfl⟩
  · intro A B
    let f : PshHom (dirColim (prodDiag A B)) (pshProd (dirColim A) (dirColim B)) :=
      { app := fun c => Quot.lift (fun a => (Quot.mk (DirColimRel A c) ⟨a.1, a.2.1⟩, Quot.mk (DirColimRel B c) ⟨a.1, a.2.2⟩))
          (fun a b ⟨k, ha, hb, e⟩ => Prod.ext (Quot.sound ⟨k, ha, hb, congrArg Prod.fst e⟩)
            (Quot.sound ⟨k, ha, hb, congrArg Prod.snd e⟩))
        nat := by intro c d h x; induction x using Quot.ind; rfl }
    refine ⟨bijIso f fun c => ⟨?_, ?_⟩⟩
    · intro a b e
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      obtain ⟨k, ha, hb, ek⟩ := colim_exact A c (congrArg Prod.fst e)
      obtain ⟨l, ha', hb', el⟩ := colim_exact B c (congrArg Prod.snd e)
      obtain ⟨m, hk, hl⟩ := I.directed k l
      apply Quot.sound
      refine ⟨m, I.trans ha hk, I.trans hb hk, Prod.ext ?_ ?_⟩
      · change (A.map (I.trans ha hk)).app c a.2.1 = (A.map (I.trans hb hk)).app c b.2.1
        exact (trans_app A ha hk c a.2.1).trans ((congrArg ((A.map hk).app c) ek).trans (trans_app A hb hk c b.2.1).symm)
      · change (B.map (I.trans ha' hl)).app c a.2.2 = (B.map (I.trans hb' hl)).app c b.2.2
        exact (trans_app B ha' hl c a.2.2).trans ((congrArg ((B.map hl).app c) el).trans (trans_app B hb' hl c b.2.2).symm)
    · rintro ⟨a,b⟩
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      obtain ⟨k, ha, hb⟩ := I.directed a.1 b.1
      exact ⟨Quot.mk _ ⟨k, ((A.map ha).app c a.2, (B.map hb).app c b.2)⟩,
        Prod.ext (Quot.sound ⟨k, I.refl k, ha, refl_app A k c _⟩)
          (Quot.sound ⟨k, I.refl k, hb, refl_app B k c _⟩)⟩
  · intro A B α β
    let f : PshHom (dirColim (eqDiag α β)) (pshEq (dirColimMap α) (dirColimMap β)) :=
      { app := fun c => Quot.lift (fun a => ⟨Quot.mk (DirColimRel A c) ⟨a.1, a.2.val⟩,
          congrArg (fun x => Quot.mk (DirColimRel B c) ⟨a.1,x⟩) a.2.property⟩)
          (fun a b ⟨k, ha, hb, e⟩ => Subtype.ext (Quot.sound ⟨k, ha, hb, congrArg Subtype.val e⟩))
        nat := by intro c d h x; induction x using Quot.ind; rfl }
    refine ⟨bijIso f fun c => ⟨?_, ?_⟩⟩
    · intro a b e
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      obtain ⟨k, ha, hb, ek⟩ := colim_exact A c (congrArg Subtype.val e)
      exact Quot.sound ⟨k, ha, hb, Subtype.ext ek⟩
    · rintro ⟨a,e⟩
      induction a using Quot.ind with | _ a =>
      obtain ⟨k, ha, hb, ek⟩ := colim_exact B c e
      have hα := congrArg (fun f => f.app c a.2) (α.nat ha)
      have hβ := congrArg (fun f => f.app c a.2) (β.nat ha)
      refine ⟨Quot.mk _ ⟨k, ⟨(A.map ha).app c a.2, hα.trans (ek.trans hβ.symm)⟩⟩, Subtype.ext ?_⟩
      exact Quot.sound ⟨k, I.refl k, ha, refl_app A k c _⟩

def rep {C : SmallCat} (d : C.Ob) : Psh C :=
  ⟨fun c => C.Hom c d, fun f g => C.comp g f, fun _ => C.comp_id, fun g f x => (C.comp_assoc x g f).symm⟩

def fromRep {C : SmallCat} {X : Psh C} (v : ∀ c, X.obj c) : PshHom (coprodRep C) X :=
  ⟨fun _ a => X.map a.2 (v a.1), fun f a => X.map_comp a.2 f _⟩

theorem projective (C : SmallCat) : IsRegularProjective (coprodRep C) := by
  classical
  intro X Y p hp f
  choose v hv using fun c => hp c (f.app c ⟨c,C.id c⟩)
  refine ⟨fromRep v, hom_ext fun c a => ?_⟩
  rcases a with ⟨d,h⟩
  change p.app c (X.map h (v d)) = f.app c ⟨d,h⟩
  rw [p.nat, hv]
  have hn := f.nat h ⟨d,C.id d⟩
  change f.app c ⟨d,C.comp (C.id d) h⟩ = Y.map h (f.app d ⟨d,C.id d⟩) at hn
  rw [C.id_comp] at hn
  exact hn.symm

theorem generator (C : SmallCat) : IsGenerator (coprodRep C) ↔ IsStronglyConnected C := by
  classical
  constructor
  · intro hg c d
    by_contra hn
    let Y : Psh C := ⟨fun _ => Bool, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩
    let f : PshHom (rep d) Y := ⟨fun _ _ => true, fun _ _ => rfl⟩
    let g : PshHom (rep d) Y := ⟨fun _ _ => false, fun _ _ => rfl⟩
    have e := hg f g (fun k => False.elim (hn ⟨k.app c ⟨c,C.id c⟩⟩))
    exact Bool.noConfusion (congrArg (fun h => h.app d (C.id d)) e)
  · intro hs X Y f g e
    apply hom_ext
    intro c x
    let v : ∀ d, X.obj d := fun d => if h : d = c then h ▸ x else X.map (Classical.choice (hs d c)) x
    have hv : v c = x := by simp [v]
    have h := congrArg (fun k : PshHom (coprodRep C) Y => k.app c ⟨c,C.id c⟩) (e (fromRep v))
    change f.app c (X.map (C.id c) (v c)) = g.app c (X.map (C.id c) (v c)) at h
    simpa only [X.map_id, hv] using h

def Ndir : DirectedPoset := ⟨Nat, (· ≤ ·), le_refl, fun h l => le_trans h l, ⟨0⟩, fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩⟩

def Bounded (K : Psh SimplexCat) (n : Nat) (c : SimplexCat.Ob) (x : K.obj c) :=
  ∃ d : SimplexCat.Ob, (show Nat from d) ≤ n ∧ ∃ (a : SimplexCat.Hom c d) (y : K.obj d), K.map a y = x

def truncK (K : Psh SimplexCat) (n : Nat) : Psh SimplexCat :=
  ⟨fun c => {x : K.obj c // Bounded K n c x},
    fun h x => ⟨K.map h x.val, by
      obtain ⟨d, hd, a, y, e⟩ := x.property
      exact ⟨d, hd, SimplexCat.comp a h, y, by rw [K.map_comp, e]⟩⟩,
    fun c x => Subtype.ext (K.map_id c x.val), fun g f x => Subtype.ext (K.map_comp g f x.val)⟩

def truncD (K : Psh SimplexCat) : DirDiag Ndir SimplexCat where
  obj := truncK K
  map := fun h => ⟨fun c x => ⟨x.val, by
    obtain ⟨d, hd, a, y, e⟩ := x.property
    exact ⟨d, le_trans hd h, a, y, e⟩⟩, fun _ _ => rfl⟩
  map_refl := fun _ => rfl
  map_trans := fun _ _ => rfl

def toTrunc (K : Psh SimplexCat) : PshHom K (dirColim (truncD K)) where
  app := fun c x => Quot.mk _ ⟨c, ⟨x, ⟨c, le_rfl, SimplexCat.id c, x, K.map_id c x⟩⟩⟩
  nat := by
    intro c d a x
    apply Quot.sound
    exact ⟨Nat.max (show Nat from c) (show Nat from d), @le_max_left Nat _ (show Nat from c) (show Nat from d), @le_max_right Nat _ (show Nat from c) (show Nat from d), rfl⟩

theorem boundedK (K : Psh SimplexCat) (hk : IsCompact K) :
    ∃ n : Nat, ∀ c x, Bounded K n c x := by
  obtain ⟨n, g, e⟩ := hk Ndir (truncD K) (toTrunc K)
  refine ⟨n, fun c x => ?_⟩
  have h := congrArg (fun f => f.app c x) e
  let forget : (dirColim (truncD K)).obj c → K.obj c :=
    Quot.lift (fun a => a.2.val) (fun _ _ ⟨k, ha, hb, he⟩ => congrArg Subtype.val he)
  have hh : (g.app c x).val = x := congrArg forget h
  exact hh ▸ (g.app c x).property

theorem not_gen (K : Psh SimplexCat) (hk : IsCompact K) : ¬ IsGenerator K := by
  classical
  obtain ⟨n, hn⟩ := boundedK K hk
  let d : SimplexCat.Ob := n + 1
  let X := rep d
  let Y : Psh SimplexCat :=
    ⟨fun c => ∀ b, SimplexCat.Hom b c → Prop,
      fun a p b h => p b (SimplexCat.comp a h),
      fun c x => by funext b h; rw [SimplexCat.id_comp],
      fun g f x => by funext b h; rw [SimplexCat.comp_assoc]⟩
  let f : PshHom X Y := ⟨fun _ _ _ _ => True, fun _ _ => rfl⟩
  let g : PshHom X Y :=
    ⟨fun _ x b h => ¬ Function.Surjective (SimplexCat.comp x h).val,
      fun a x => rfl⟩
  intro hg
  have e := hg f g (fun k => hom_ext fun c x => by
    obtain ⟨l, hl, a, y, he⟩ := hn c x
    have eq := k.nat a y
    rw [he] at eq
    change k.app c x = SimplexCat.comp (k.app l y) a at eq
    funext b h
    change True = (¬ Function.Surjective (SimplexCat.comp (k.app c x) h).val)
    rw [eq]
    apply propext
    refine ⟨fun _ hs => ?_, fun _ => trivial⟩
    have hs' : Function.Surjective (k.app l y).val := fun z => by
      obtain ⟨w, hw⟩ := hs z
      exact ⟨a.val (h.val w), hw⟩
    have hc := Fintype.card_le_of_surjective _ hs'
    simp only [Fintype.card_fin] at hc
    change n + 1 + 1 ≤ (show Nat from l) + 1 at hc
    omega)
  have he := congrArg (fun t => t.app d (SimplexCat.id d) d (SimplexCat.id d)) e
  change True = (¬ Function.Surjective (SimplexCat.comp (SimplexCat.id d) (SimplexCat.id d)).val) at he
  have htrue : True := trivial
  have hnots : ¬ Function.Surjective (SimplexCat.comp (SimplexCat.id d) (SimplexCat.id d)).val := he ▸ htrue
  exact hnots (fun z => ⟨z,rfl⟩)

def discreteBool : SmallCat :=
  ⟨Bool, fun a b => PLift (a = b), fun _ => ⟨rfl⟩, fun g f => ⟨f.down.trans g.down⟩,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

def emptyCat : SmallCat :=
  ⟨Empty, fun a _ => Empty.elim a, fun a => Empty.elim a,
    fun {a} => Empty.elim a, fun {a} => Empty.elim a,
    fun {a} => Empty.elim a, fun {a} => Empty.elim a⟩

end OMA.P_mo_434896

open OMA.P_mo_434896

theorem OMA.solution : type_of% @OMA.S_mo_434896.main := by
  have hs : IsStronglyConnected SimplexCat := fun c d => ⟨⟨fun _ => ⟨0, Nat.zero_lt_succ _⟩, fun _ _ _ => le_rfl⟩⟩
  have hd : ¬ IsStronglyConnected discreteBool := fun h => by
    obtain ⟨⟨e⟩⟩ := h true false
    contradiction
  refine ⟨⟨hs, (generator _).2 hs, projective _, not_gen⟩, commute, generator,
    ⟨discreteBool, hd, fun h => hd ((generator _).1 h)⟩, ⟨emptyCat, coprodRep emptyCat, ?_, (generator _).2 (fun c => Empty.elim c), projective _⟩⟩
  intro I D f
  exact ⟨Classical.choice I.nonempty, ⟨fun c => Empty.elim c, fun {c} => Empty.elim c⟩, hom_ext fun c => Empty.elim c⟩
