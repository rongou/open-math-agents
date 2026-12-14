import OMAStatements.S_mo_345999
import Mathlib

open OMA.S_mo_345999

namespace OMA.P_mo_345999

lemma nt_ext {C : SmallCat} {D : SmallCat} {F G : CatFunctor C D}
    (α β : NatTrans F G) (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α
  cases β
  congr
  funext x
  exact h x

lemma char (B : Bicat) (t : Biterminal B) :
    IsLocallyFaithful B t ↔
      ∀ {x y : B.Obj} {f g : B.Hom x y} (α β : B.TwoCell f g),
      (∀ p : B.Hom t.term x, B.hcomp2 α (B.id2 p) = B.hcomp2 β (B.id2 p)) → α = β := by
  constructor
  · intro h x y f g α β e
    exact h x y α β (nt_ext _ _ e)
  · intro h x y f g α β e
    exact h α β (fun p => congrArg (fun η => NatTrans.app η p) e)

lemma strong (B : Bicat) (t : Biterminal B) (h : IsStronglyWellPointed B t) :
    IsLocallyFaithful B t ∧ IsLocallyConservative B t ∧ IsOneCellWellPointed B t := by
  refine ⟨fun x y => (h x y).1, ?_, ?_⟩
  · intro x y f g α ⟨η, h₁, h₂⟩
    let P := pointsActionFunctor B t x y
    obtain ⟨β, e⟩ := (h x y).2 η
    refine ⟨β, (h x y).1 _ _ ?_, (h x y).1 _ _ ?_⟩
    · have e' := congrArg (fun k => NatTrans.vcomp k (whiskerPoints B t α)) e
      exact (P.map_comp β α).trans (e'.trans (h₁.trans (P.map_id f).symm))
    · have e' := congrArg (fun k => NatTrans.vcomp (whiskerPoints B t α) k) e
      exact (P.map_comp α β).trans (e'.trans (h₂.trans (P.map_id g).symm))
  · intro x y f g ⟨ι⟩
    let P := pointsActionFunctor B t x y
    obtain ⟨α, a⟩ := (h x y).2 ι.hom
    obtain ⟨β, b⟩ := (h x y).2 ι.inv
    refine ⟨⟨α, β, (h x y).1 _ _ ?_, (h x y).1 _ _ ?_⟩⟩
    · have e := congrArg₂ NatTrans.vcomp b a
      exact (P.map_comp β α).trans (e.trans ((nt_ext _ _ ι.inv_hom_id).trans (P.map_id f).symm))
    · have e := congrArg₂ NatTrans.vcomp a b
      exact (P.map_comp α β).trans (e.trans ((nt_ext _ _ ι.hom_inv_id).trans (P.map_id g).symm))

lemma eqplift {p : Prop} (a b : PLift p) : a = b := by cases a; cases b; rfl

lemma disc_faith (C : SmallCat) (t : HasTerminal C) :
    IsLocallyFaithful (DiscBicat C) (DiscBiterminal C t) := by
  intro x y f g α β h
  exact eqplift α β

def discIso (C : SmallCat) (t : HasTerminal C) {x y : C.Obj} (f g : C.Hom x y)
    (h : ∀ p : C.Hom t.term x, C.comp f p = C.comp g p) :
    NatIso (postCompPoints (DiscBicat C) (DiscBiterminal C t) f)
      (postCompPoints (DiscBicat C) (DiscBiterminal C t) g) where
  hom := ⟨fun p => ⟨h p⟩, fun _ => eqplift _ _⟩
  inv := ⟨fun p => ⟨(h p).symm⟩, fun _ => eqplift _ _⟩
  inv_hom_id := fun _ => eqplift _ _
  hom_inv_id := fun _ => eqplift _ _

lemma disc_one (C : SmallCat) (t : HasTerminal C) :
    IsOneCellWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t := by
  constructor
  · intro h x y f g e
    obtain ⟨ι⟩ := h f g ⟨discIso C t f g e⟩
    exact ι.hom.down
  · intro h x y f g ⟨ι⟩
    have e : f = g := h f g (fun p => (ι.hom.app p).down)
    subst g
    exact ⟨⟨⟨rfl⟩, ⟨rfl⟩, rfl, rfl⟩⟩

lemma disc_strong (C : SmallCat) (t : HasTerminal C) :
    IsStronglyWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t := by
  constructor
  · intro h
    exact (disc_one C t).mp (strong _ _ h).2.2
  · intro h x y
    refine ⟨disc_faith C t x y, ?_⟩
    intro f g η
    have e : f = g := h f g (fun p => (η.app p).down)
    subst g
    exact ⟨⟨rfl⟩, nt_ext _ _ (fun _ => eqplift _ _)⟩

def catTerm : Biterminal CatBicat where
  term := TerminalCat
  equivTerminal := fun b =>
    { toFun := ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
      invFun := ⟨fun _ => ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩,
        fun _ => ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
      unitIso := ⟨⟨fun _ => ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ => rfl⟩,
        ⟨fun _ => ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
      counitIso := ⟨⟨fun _ => PUnit.unit, fun _ => rfl⟩,
        ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩ }

def pt (C : SmallCat.{0,0}) (x : C.Obj) : CatFunctor TerminalCat C :=
  ⟨fun _ => x, fun _ => C.id x, fun _ => rfl, fun _ _ => (C.id_left _).symm⟩

def ptHom {C : SmallCat.{0,0}} {x y : C.Obj} (f : C.Hom x y) :
    NatTrans (pt C x) (pt C y) :=
  ⟨fun _ => f, fun _ => by change C.comp (C.id y) f = C.comp f (C.id x); rw [C.id_left, C.id_right]⟩

lemma pt_eta {C : SmallCat.{0,0}} (p : CatFunctor TerminalCat C) :
    pt C (p.obj PUnit.unit) = p := by
  cases p with
  | mk obj map mi mc =>
    have ho : (fun _ : TerminalCat.Obj => obj PUnit.unit) = obj := by funext x; cases x; rfl
    simp only [pt]
    congr
    funext x y f
    cases x; cases y; cases f
    exact (mi PUnit.unit).symm

lemma catStrong : IsStronglyWellPointed CatBicat catTerm := by
  intro C D
  change SmallCat.{0,0} at C D
  constructor
  · intro F G α β e
    refine nt_ext _ _ (fun x => ?_)
    have h := congrArg (fun η => (η.app (pt C x)).app PUnit.unit) e
    change D.comp (α.app x) (F.map (C.id x)) = D.comp (β.app x) (F.map (C.id x)) at h
    rwa [F.map_id, D.id_right, D.id_right] at h
  · intro F G η
    let α : NatTrans F G := ⟨fun x => (η.app (pt C x)).app PUnit.unit, fun {x y} f => by
      have h := congrArg (fun θ => θ.app PUnit.unit) (η.naturality (ptHom f))
      change D.comp (D.comp (D.id (G.obj y)) (G.map f)) ((η.app (pt C x)).app PUnit.unit) =
        D.comp ((η.app (pt C y)).app PUnit.unit) (D.comp (D.id (F.obj y)) (F.map f)) at h
      exact (congrArg (fun k => D.comp k ((η.app (pt C x)).app PUnit.unit)) (D.id_left (G.map f))).symm.trans
        (h.trans (congrArg (fun k => D.comp ((η.app (pt C y)).app PUnit.unit) k) (D.id_left (F.map f))))⟩
    refine ⟨α, nt_ext _ _ (fun p => nt_ext _ _ (fun z => ?_))⟩
    cases z
    rw [← pt_eta p]
    change D.comp (α.app _) (F.map (C.id _)) = _
    rw [F.map_id, D.id_right]
    rfl

def cap (a b : Bool) : Nat := if b then 1 else if a then 0 else 2
abbrev H (a b : Bool) := Fin (cap a b)

def hid (a : Bool) : H a a := ⟨0, by cases a <;> decide⟩

def hc {a b c : Bool} (g : H b c) (f : H a b) : H a c :=
  ⟨(g.val + f.val) % cap a c, Nat.mod_lt _ (by
    have hf := f.isLt; have hg := g.isLt
    cases a <;> cases b <;> cases c <;> simp_all [cap])⟩

def Csmall : SmallCat.{0,0} where
  Obj := Bool
  Hom := H
  id := hid
  comp := hc
  id_left := by intro a b f; cases a <;> cases b <;> decide +revert
  id_right := by intro a b f; cases a <;> cases b <;> decide +revert
  assoc := by intro a b c d h g f; cases a <;> cases b <;> cases c <;> cases d <;> decide +revert

lemma eqfin1 (a b : Fin 1) : a = b := Subsingleton.elim a b

def CT : HasTerminal Csmall :=
  ⟨true, fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => eqfin1 _ _⟩

lemma witnessA : ∃ (B : Bicat.{0,0,0}) (t : Biterminal B),
    IsLocallyFaithful B t ∧ IsLocallyConservative B t ∧
      ¬ IsOneCellWellPointed B t ∧ ¬ IsStronglyWellPointed B t := by
  have hn : ¬ IsOneCatWellPointed Csmall CT := by
    intro h
    have e := h (x := false) (y := false) ⟨0, by decide⟩ ⟨1, by decide⟩ (fun p => Fin.elim0 p)
    exact (by decide : (0 : Fin 2) ≠ 1) e
  refine ⟨DiscBicat Csmall, DiscBiterminal Csmall CT, disc_faith _ _, ?_, ?_, ?_⟩
  · intro x y f g α _
    exact ⟨⟨α.down.symm⟩, rfl, rfl⟩
  · exact fun h => hn ((disc_one _ _).mp h)
  · exact fun h => hn ((disc_strong _ _).mp h)

def hz {a b : Bool} (f : H a b) : H a b := ⟨0, Nat.zero_lt_of_lt f.isLt⟩

def hv {a b : Bool} (g f : H a b) : H a b :=
  ⟨(g.val + f.val) % cap a b, Nat.mod_lt _ (Nat.zero_lt_of_lt f.isLt)⟩

def Bsmall : Bicat.{0,0,0} where
  Obj := Bool
  Hom := H
  TwoCell := fun {a b} _ _ => H a b
  id2 := hz
  vcomp := hv
  vcomp_id_left := by intro a b f g α; cases a <;> cases b <;> decide +revert
  vcomp_id_right := by intro a b f g α; cases a <;> cases b <;> decide +revert
  vcomp_assoc := by intro a b f g h k γ β α; cases a <;> cases b <;> decide +revert
  id1 := hid
  hcomp := hc
  hcomp2 := hc
  hcomp2_id := by intro a b c g f; cases a <;> cases b <;> cases c <;> decide +revert
  interchange := by intro a b c g g' g'' f f' f'' β₂ β₁ α₂ α₁; cases a <;> cases b <;> cases c <;> decide +revert
  assocIso := fun {a b c d} h g f =>
    ⟨hz (hc (hc h g) f), hz (hc h (hc g f)), rfl, rfl⟩
  assoc_nat := by intro a b c d h h' g g' f f' γ β α; cases a <;> cases b <;> cases c <;> cases d <;> decide +revert
  leftUnitor := fun f => ⟨hz f, hz f, rfl, rfl⟩
  leftUnitor_nat := by intro a b f g α; cases a <;> cases b <;> decide +revert
  rightUnitor := fun f => ⟨hz f, hz f, rfl, rfl⟩
  rightUnitor_nat := by intro a b f g α; cases a <;> cases b <;> decide +revert
  pentagon := by intro a b c d e k h g f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +revert
  triangle := by intro a b c g f; cases a <;> cases b <;> cases c <;> decide +revert

def BT : Biterminal Bsmall where
  term := true
  equivTerminal := fun b =>
    { toFun := ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
      invFun := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨0, Nat.zero_lt_one⟩,
        fun _ => eqfin1 _ _, fun _ _ => eqfin1 _ _⟩
      unitIso := ⟨⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => eqfin1 _ _⟩,
        ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => eqfin1 _ _⟩,
        fun _ => eqfin1 _ _, fun _ => eqfin1 _ _⟩
      counitIso := ⟨⟨fun _ => PUnit.unit, fun _ => rfl⟩,
        ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩ }

lemma witnessB : ∃ (B : Bicat.{0,0,0}) (t : Biterminal B),
    ¬ IsLocallyFaithful B t ∧ ¬ IsStronglyWellPointed B t := by
  have hn : ¬ IsLocallyFaithful Bsmall BT := by
    intro h
    have e := (char _ _).mp h (x := false) (y := false)
      (f := ⟨0, by decide⟩) (g := ⟨0, by decide⟩)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (fun p => Fin.elim0 p)
    exact (by decide : (0 : Fin 2) ≠ 1) e
  exact ⟨Bsmall, BT, hn, fun h => hn (strong _ _ h).1⟩

end OMA.P_mo_345999

open OMA.P_mo_345999

theorem OMA.solution : type_of% @OMA.S_mo_345999.main := by
  exact ⟨char, strong, fun C t => ⟨disc_faith C t, disc_one C t, disc_strong C t⟩,
    ⟨catTerm, catStrong⟩, witnessA, witnessB⟩
