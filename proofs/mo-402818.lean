import OMAStatements.S_mo_402818
import Mathlib

open OMA.S_mo_402818

namespace OMA.P_mo_402818

def reflIso (C : SmallCat) (X : C.Obj) : CatIso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

def eqIso (C : SmallCat) {X Y : C.Obj} (h : X = Y) : CatIso C X Y := by
  subst Y
  exact reflIso C X

def symIso {C : SmallCat} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

def transIso {C : SmallCat} {X Y Z : C.Obj} (e : CatIso C X Y) (f : CatIso C Y Z) :
    CatIso C X Z := by
  refine ⟨C.comp e.hom f.hom, C.comp f.inv e.inv, ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc f.hom f.inv e.inv,
      f.hom_inv, C.id_comp, e.hom_inv]
  · rw [C.comp_assoc, ← C.comp_assoc e.inv e.hom f.hom,
      e.inv_hom, C.id_comp, f.inv_hom]

def opIso {C : SmallCat} (M : SymMonStructure C) {X Y U V : C.Obj}
    (e : CatIso C X Y) (f : CatIso C U V) : CatIso C (M.op X U) (M.op Y V) :=
  ⟨M.opHom e.hom f.hom, M.opHom e.inv f.inv,
    by rw [← M.opHom_comp, e.hom_inv, f.hom_inv, M.opHom_id],
    by rw [← M.opHom_comp, e.inv_hom, f.inv_hom, M.opHom_id]⟩

abbrev disc (α : Type) : SmallCat where
  Obj := α
  Hom X Y := PLift (X = Y)
  id X := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

def discMon (α : Type) (op : α → α → α) (u : α)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (hl : ∀ a, op u a = a) (hr : ∀ a, op a u = a)
    (hc : ∀ a b, op a b = op b a) : SymMonStructure (disc α) where
  op := op
  opHom f g := ⟨congrArg₂ op f.down g.down⟩
  opHom_id _ _ := Subsingleton.elim _ _
  opHom_comp _ _ _ _ := Subsingleton.elim _ _
  unit := u
  assoc a b c := eqIso _ (ha a b c)
  leftUnit a := eqIso _ (hl a)
  rightUnit a := eqIso _ (hr a)
  braid a b := eqIso _ (hc a b)

abbrev rig (α : Type) [CommSemiring α] : RigCategory where
  C := disc α
  addM := discMon α (· + ·) 0 add_assoc zero_add add_zero add_comm
  mulM := discMon α (· * ·) 1 mul_assoc one_mul mul_one mul_comm
  distLeft a b c := eqIso (disc α) (mul_add a b c)
  distRight a b c := eqIso (disc α) (add_mul a b c)
  absorbLeft a := eqIso (disc α) (zero_mul a)
  absorbRight a := eqIso (disc α) (mul_zero a)

abbrev ringZ : RingCategory where
  toRigCategory := rig ℤ
  neg := fun a => -(a : ℤ)
  add_neg a := eqIso (disc ℤ) (add_neg_cancel (a : ℤ))

def BHom (X Y : Bool) := {b : Bool // b = true → X = true ∧ Y = true}

def bComp {X Y Z : Bool} (f : BHom X Y) (g : BHom Y Z) : BHom X Z :=
  ⟨f.val && g.val, fun h => by
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨(f.property hh.1).1, (g.property hh.2).2⟩⟩

def bCat : SmallCat where
  Obj := Bool
  Hom := BHom
  id X := ⟨X, fun h => ⟨h,h⟩⟩
  comp := bComp
  id_comp f := by
    apply Subtype.ext
    change (_ && f.val) = f.val
    cases h : f.val
    · simp
    · rw [(f.property h).1]; rfl
  comp_id f := by
    apply Subtype.ext
    change (f.val && _) = f.val
    cases h : f.val
    · rfl
    · rw [(f.property h).2]; rfl
  comp_assoc f g h := by
    apply Subtype.ext
    exact Bool.and_assoc _ _ _

def bMon : SymMonStructure bCat where
  op := (· && ·)
  opHom f g := ⟨f.val && g.val, fun h => by
    have hh := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁,h₂⟩ := f.property hh.1
    obtain ⟨h₃,h₄⟩ := g.property hh.2
    simp [h₁,h₂,h₃,h₄]⟩
  opHom_id _ _ := rfl
  opHom_comp f g h k := by
    apply Subtype.ext
    change ((f.val && g.val) && (h.val && k.val)) = ((f.val && h.val) && (g.val && k.val))
    cases f.val <;> cases g.val <;> cases h.val <;> cases k.val <;> rfl
  unit := true
  assoc a b c := eqIso bCat (Bool.and_assoc a b c)
  leftUnit a := eqIso bCat (by cases a <;> rfl)
  rightUnit a := eqIso bCat (by cases a <;> rfl)
  braid a b := eqIso bCat (Bool.and_comm a b)

def bZero : SymMonWithZero where
  C := bCat
  M := bMon
  zero := false
  isZero := by
    constructor <;> intro X
    · refine ⟨⟨false, by simp⟩, trivial, ?_⟩
      intro f _
      apply Subtype.ext
      cases h : f.val
      · rfl
      · exact Bool.noConfusion (f.property h).1
    · refine ⟨⟨false, by simp⟩, trivial, ?_⟩
      intro f _
      apply Subtype.ext
      cases h : f.val
      · rfl
      · exact Bool.noConfusion (f.property h).2
  absorbLeft a := eqIso bCat (by cases a <;> rfl)
  absorbRight a := eqIso bCat (by cases a <;> rfl)

end OMA.P_mo_402818

open OMA.P_mo_402818

theorem OMA.solution : type_of% @OMA.S_mo_402818.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S h X
    obtain ⟨f, _, _⟩ := S.isZero.2 X
    obtain ⟨g, hg, hh⟩ := h f
    exact ⟨⟨f, g, hg, hh⟩⟩
  · refine ⟨bZero, true, ?_⟩
    rintro ⟨e⟩
    have hf : e.hom.val = false := by
      cases h : e.hom.val
      · rfl
      · exact Bool.noConfusion (e.hom.property h).2
    have he := congrArg Subtype.val e.hom_inv
    change (e.hom.val && e.inv.val) = true at he
    simp [hf] at he
  · intro R
    refine ⟨fun X => ⟨reflIso _ X⟩, ?_, ?_, ?_,
      fun a b c => ⟨R.addM.assoc a b c⟩, fun a b => ⟨R.addM.braid a b⟩,
      fun a => ⟨R.addM.leftUnit a⟩, fun a b c => ⟨R.mulM.assoc a b c⟩,
      fun a b => ⟨R.mulM.braid a b⟩, fun a => ⟨R.mulM.leftUnit a⟩,
      fun a b c => ⟨R.distLeft a b c⟩, fun a => ⟨R.absorbLeft a⟩⟩
    · rintro X Y ⟨e⟩
      exact ⟨symIso e⟩
    · rintro X Y Z ⟨e⟩ ⟨f⟩
      exact ⟨transIso e f⟩
    · rintro X Y U V ⟨e⟩ ⟨f⟩
      exact ⟨⟨opIso R.addM e f⟩, ⟨opIso R.mulM e f⟩⟩
  · exact fun R A => ⟨R.add_neg A⟩
  · refine ⟨ringZ, (1 : ℤ), ?_⟩
    rintro ⟨e⟩
    exact one_ne_zero e.hom.down
  · refine ⟨rig ℕ, (1 : ℕ), ?_, ?_⟩
    · rintro ⟨e⟩
      exact one_ne_zero e.hom.down
    · rintro Y ⟨e⟩
      have h : 1 + (Y : ℕ) = 0 := e.hom.down
      exact Nat.succ_ne_zero (Y : ℕ) (by simpa [Nat.add_comm] using h)
