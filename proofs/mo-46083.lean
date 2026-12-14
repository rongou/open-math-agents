import OMAStatements.S_mo_46083

open OMA.S_mo_46083
open CategoryTheory

namespace OMA.P_mo_46083

universe u v

def Ext (C : Type u) (_c0 : C) : Type u := Option C

section
variable {C : Type u} [Category.{v} C] (c0 : C)

def fo : Ext C c0 → C
  | some a => a
  | none => c0

def ExtHom (X Y : Ext C c0) : Type v :=
  { g : fo c0 X ⟶ fo c0 Y // Y = none → X = none }

instance extCat : Category.{v} (Ext C c0) where
  Hom X Y := ExtHom c0 X Y
  id X := ⟨𝟙 _, fun h => h⟩
  comp f g := ⟨f.1 ≫ g.1, fun h => f.2 (g.2 h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def iF : C ⥤ Ext C c0 where
  obj x := (some x : Option C)
  map g := (⟨g, fun h => by cases h⟩ : ExtHom c0 (some _) (some _))
  map_id _ := rfl
  map_comp _ _ := rfl

def rF : Ext C c0 ⥤ C where
  obj X := fo c0 X
  map g := (g : ExtHom c0 _ _).1
  map_id _ := rfl
  map_comp _ _ := rfl

def iFF : (iF c0).FullyFaithful where
  preimage g := (g : ExtHom c0 _ _).1
  map_preimage _ := rfl
  preimage_map _ := rfl

def adj : rF c0 ⊣ iF c0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun g => (⟨g, fun h => by cases h⟩ : ExtHom c0 X (some Y))
          invFun := fun g => (g : ExtHom c0 X (some Y)).1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

end

theorem part1 (C : Type u) [Category.{v} C] : Nonempty C ↔
      ∃ (D : Type u) (_ : Category.{v} D) (i : C ⥤ D) (r : D ⥤ C) (p : D),
        Nonempty i.FullyFaithful ∧ Nonempty (r ⊣ i) ∧
        (∀ x : C, IsEmpty (i.obj x ≅ p)) ∧
        (∀ y : D, IsEmpty (y ≅ p) → ∃ x : C, i.obj x = y) := by
  constructor
  · rintro ⟨c0⟩
    refine ⟨Ext C c0, extCat c0, iF c0, rF c0, (none : Option C), ⟨iFF c0⟩, ⟨adj c0⟩, ?_, ?_⟩
    · intro x
      refine ⟨fun e => ?_⟩
      have h := (e.hom : ExtHom c0 (some x) none).2 rfl
      cases h
    · intro y hy
      cases y with
      | none => exact (hy.false (Iso.refl _)).elim
      | some x => exact ⟨x, rfl⟩
  · rintro ⟨D, _, i, r, p, -⟩
    exact ⟨r.obj p⟩

theorem refl_iff {α : Type} [LinearOrder α] [Fintype α] [OrderTop α] (s : Set α) :
    Reflective s ↔ ⊤ ∈ s := by
  constructor
  · rintro ⟨r, gc⟩
    have h : (⊤ : α) ≤ (r ⊤).val := (gc ⊤ (r ⊤)).mp le_rfl
    have : (r ⊤).val = ⊤ := top_le_iff.mp h
    rw [← this]
    exact (r ⊤).2
  · intro htop
    have hex : ∀ a : α, ∃ m ∈ {y | y ∈ s ∧ a ≤ y}, ∀ b ∈ {y | y ∈ s ∧ a ≤ y}, id m ≤ id b :=
      fun a => Set.exists_min_image _ id (Set.toFinite _) ⟨⊤, htop, le_top⟩
    choose m hm hmin using hex
    refine ⟨fun a => ⟨m a, (hm a).1⟩, fun a b => ?_⟩
    show m a ≤ b.val ↔ a ≤ b.val
    constructor
    · intro h
      exact le_trans (hm a).2 h
    · intro h
      exact hmin a b.val ⟨b.2, h⟩

end OMA.P_mo_46083

theorem OMA.solution : type_of% @OMA.S_mo_46083.main := by
  refine ⟨fun C _ => OMA.P_mo_46083.part1 C, fun α _ _ _ => ⟨OMA.P_mo_46083.refl_iff, ?_⟩⟩
  refine ⟨
    { toFun := fun s => {x | x.val ∈ s.val}
      invFun := fun t => ⟨insert ⊤ (Subtype.val '' t),
        (OMA.P_mo_46083.refl_iff _).mpr (Set.mem_insert _ _)⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }⟩
  · intro s
    apply Subtype.ext
    ext y
    by_cases hy : y = ⊤
    · subst hy
      simp only [Set.mem_insert_iff, true_or, true_iff]
      exact (OMA.P_mo_46083.refl_iff _).mp s.2
    · simp [hy]
  · intro t
    ext x
    simp [x.2]
  · intro s s'
    simp only [Equiv.coe_fn_mk]
    constructor
    · intro h y hy
      by_cases hyt : y = ⊤
      · subst hyt
        exact (OMA.P_mo_46083.refl_iff _).mp s'.2
      · exact h (show (⟨y, hyt⟩ : {x : α // x ≠ ⊤}) ∈ {x : {x : α // x ≠ ⊤} | x.val ∈ s.val} from hy)
    · intro h x hx
      exact h hx
