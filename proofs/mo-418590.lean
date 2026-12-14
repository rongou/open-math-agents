import OMAStatements.S_mo_418590

open OMA.S_mo_418590

namespace OMA.P_mo_418590

universe u

def fiberTop {A : Type u} {B : Type} (label : A → B) : TopSpace.{u} where
  carrier := A
  IsOpen U := ∀ x y, label x = label y → (U x ↔ U y)
  isOpen_univ _ _ _ := Iff.rfl
  isOpen_inter U V hU hV x y e := by
    change (U x ∧ V x) ↔ (U y ∧ V y)
    rw [hU x y e, hV x y e]
  isOpen_sUnion F hF x y e := by
    constructor
    · rintro ⟨U, hFU, hUx⟩
      exact ⟨U, hFU, (hF U hFU x y e).mp hUx⟩
    · rintro ⟨U, hFU, hUy⟩
      exact ⟨U, hFU, (hF U hFU x y e).mpr hUy⟩

abbrev A := ULift.{u} Bool
abbrev R := A.{u} × A.{u}

def tag (p : R.{u}) : Bool := p.1.down != p.2.down

def OT : TopSpace.{u} := fiberTop (fun _ : A.{u} => true)
def MT : TopSpace.{u} := fiberTop (tag : R.{u} → Bool)

lemma tag_symm (p : R.{u}) : tag (p.2, p.1) = tag p := by
  rcases p with ⟨⟨a⟩, ⟨b⟩⟩
  cases a <;> cases b <;> rfl

lemma tag_chain (x y z : A.{u}) :
    tag (x,z) = (tag (y,z) != tag (x,y)) := by
  rcases x with ⟨a⟩
  rcases y with ⟨b⟩
  rcases z with ⟨c⟩
  cases a <;> cases b <;> cases c <;> rfl

lemma tag_comp (g f : R.{u}) (h : g.1 = f.2) :
    tag (f.1,g.2) = (tag g != tag f) := by
  rcases g with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  change a = d at h
  subst a
  exact tag_chain c d b

lemma tag_diag (x : A.{u}) : tag (x,x) = false := by
  rcases x with ⟨a⟩
  cases a <;> rfl

lemma tag_canon (b : Bool) : tag (⟨false⟩,⟨b⟩) = b := by
  cases b <;> rfl

lemma tag_ne (x : A.{u}) : tag (x,⟨true⟩) ≠ tag (x,⟨false⟩) := by
  rcases x with ⟨c⟩
  cases c <;> decide

def G : TopGroupoid.{u} where
  Ob := OT
  Mor := MT
  src := Prod.fst
  tgt := Prod.snd
  idMor x := (x,x)
  inv f := (f.2,f.1)
  comp p := (p.val.2.1,p.val.1.2)
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_assoc _ _ _ _ _ := rfl
  id_comp _ := rfl
  comp_id _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl
  continuous_src U hU x y _ := hU _ _ rfl
  continuous_tgt U hU x y _ := hU _ _ rfl
  continuous_id U hU x y _ := hU _ _ (by rw [tag_diag, tag_diag])
  continuous_inv U hU x y e := hU _ _ (by rw [tag_symm, tag_symm, e])
  continuous_comp U hU := by
    let V : (ProdTop MT MT).carrier → Prop :=
      fun p => U (⟨false⟩, ⟨tag p.1 != tag p.2⟩)
    refine ⟨V, ?_, ?_⟩
    · intro p hp
      refine ⟨fun g => tag g = tag p.1, fun f => tag f = tag p.2,
        ?_, ?_, rfl, rfl, ?_⟩
      · intro x y e
        change (tag x = tag p.1) ↔ (tag y = tag p.1)
        rw [e]
      · intro x y e
        change (tag x = tag p.2) ↔ (tag y = tag p.2)
        rw [e]
      · intro q e1 e2
        change U (⟨false⟩, ⟨tag q.1 != tag q.2⟩)
        change tag q.1 = tag p.1 at e1
        change tag q.2 = tag p.2 at e2
        rw [e1,e2]
        exact hp
    · intro p
      apply hU
      change tag (p.val.2.1,p.val.1.2) = tag (⟨false⟩,⟨tag p.val.1 != tag p.val.2⟩)
      rw [tag_canon]
      exact tag_comp p.val.1 p.val.2 p.property

end OMA.P_mo_418590

open OMA.P_mo_418590

theorem OMA.solution : type_of% @OMA.S_mo_418590.main := by
  intro h
  obtain ⟨H, hH, F, K, ⟨η⟩, _⟩ := h G (by
    intro x y _ U hU
    exact hU x y rfl)
  let a : G.Ob.carrier := ⟨false⟩
  let b : G.Ob.carrier := ⟨true⟩
  have e : F.obj a = F.obj b := hH _ _ ⟨F.map (a,b), F.map_src (a,b), F.map_tgt (a,b)⟩
  have ha : η.hom a = (K.obj (F.obj a), a) :=
    Prod.ext (η.src_hom a) (η.tgt_hom a)
  have hb : η.hom b = (K.obj (F.obj a), b) := by
    rw [e]
    exact Prod.ext (η.src_hom b) (η.tgt_hom b)
  let U : G.Mor.carrier → Prop := fun f => tag f = tag (η.hom a)
  have hU : G.Mor.IsOpen U := by
    intro x y e
    change tag x = tag y at e
    change (tag x = tag (η.hom a)) ↔ (tag y = tag (η.hom a))
    rw [e]
  have hc := η.continuous_hom U hU
  have eqt : tag (η.hom b) = tag (η.hom a) := (hc a b rfl).mp rfl
  rw [ha,hb] at eqt
  exact tag_ne _ eqt
