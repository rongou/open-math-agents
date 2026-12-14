import OMAStatements.S_mo_310057
import Mathlib

open OMA.S_mo_310057

namespace OMA.P_mo_310057

lemma characterize (C : PreTriangCat) (L R : C.Obj → Prop)
    (lr : ∀ {X Y}, C.IsRetract X Y → L Y → L X)
    (rr : ∀ {X Y}, C.IsRetract X Y → R Y → R X)
    (ortho : ∀ {X Y}, L X → R Y → C.HomZero X Y)
    (trunc : ∀ X, ∃ (A B : C.Obj) (u : C.Hom A X) (v : C.Hom X B),
      L A ∧ R B ∧ C.DistTriangle u v) (X : C.Obj) :
    (L X ↔ ∀ Y, R Y → C.HomZero X Y) ∧ (R X ↔ ∀ Y, L Y → C.HomZero Y X) := by
  obtain ⟨A, B, u, v, ha, hb, ht⟩ := trunc X
  refine ⟨⟨fun h Y hy => ortho h hy, ?_⟩, ⟨fun h Y hy => ortho hy h, ?_⟩⟩
  · intro h
    obtain ⟨g, hg⟩ := C.tri_exact_left ht (C.id X) (by rw [C.id_comp]; exact h B hb v)
    exact lr ⟨g, u, hg⟩ ha
  · intro h
    obtain ⟨g, hg⟩ := C.tri_exact_right ht (C.id X) (by rw [C.comp_id]; exact h A ha u)
    exact rr ⟨v, g, hg⟩ hb

lemma leftExt (C : PreTriangCat) {A B Z Y : C.Obj} {u : C.Hom A B} {v : C.Hom B Z}
    (ht : C.DistTriangle u v) (ha : C.HomZero A Y) (hz : C.HomZero Z Y) : C.HomZero B Y := by
  intro f
  obtain ⟨g, hg⟩ := C.tri_exact_right ht f (ha _)
  rw [← hg, hz g, C.comp_zero]

lemma rightExt (C : PreTriangCat) {A B Z X : C.Obj} {u : C.Hom A B} {v : C.Hom B Z}
    (ht : C.DistTriangle u v) (ha : C.HomZero X A) (hz : C.HomZero X Z) : C.HomZero X B := by
  intro f
  obtain ⟨g, hg⟩ := C.tri_exact_left ht f (hz _)
  rw [← hg, ha g, C.zero_comp]

lemma shiftedTriangle (C : PreTriangCat) {A B Z : C.Obj} {u : C.Hom A B} {v : C.Hom B Z}
    (ht : C.DistTriangle u v) (n : Nat) :
    ∃ (u' : C.Hom (C.shiftN n A) (C.shiftN n B)) (v' : C.Hom (C.shiftN n B) (C.shiftN n Z)), C.DistTriangle u' v' := by
  induction n with
  | zero => exact ⟨u, v, ht⟩
  | succ n ih =>
    obtain ⟨u', v', h⟩ := ih
    exact ⟨C.shiftHom u', C.shiftHom v', C.tri_shift h⟩

lemma shiftedZero (C : PreTriangCat) (n : Nat) : C.id (C.shiftN n C.zeroObj) = C.zero _ _ := by
  induction n with
  | zero => exact C.zeroObj_to _ _
  | succ n ih =>
    change C.id (C.shift _) = C.zero _ _
    rw [← C.shiftHom_id, ih, C.shiftHom_zero]

lemma filtered (C : PreTriangCat) (S D : C.Obj → Prop) (h : HighestWeightOrthogonal C S D)
    (M N : C.Obj) (hm : HasFiltration C S M) (hn : HasFiltration C D N) (n : Nat) :
    C.HomZero M (C.shiftN (n+1) N) := by
  induction hm with
  | of_zero => exact C.zeroObj_from _
  | of_gen hs =>
    induction hn with
    | of_zero =>
      intro f
      rw [← C.comp_id f, shiftedZero, C.comp_zero]
    | of_gen hd => exact h _ _ hs hd n
    | of_ext ht _ _ ihA ihZ =>
      obtain ⟨u', v', h'⟩ := shiftedTriangle C ht (n+1)
      exact rightExt C h' ihA ihZ
  | of_ext ht _ _ ihA ihZ => exact leftExt C ht ihA ihZ

def low (c : Int → Bool) (V : grBoolCat.Obj) : Prop := ∀ i, V i = true → c i = true
def high (c : Int → Bool) (V : grBoolCat.Obj) : Prop := ∀ i, V i = true → c i = false

lemma retract_support {X Y : grBoolCat.Obj} (h : grBoolCat.IsRetract X Y) (i : Int) (hi : X i = true) : Y i = true := by
  obtain ⟨s,r,hr⟩ := h
  have hh := congrFun (congrArg Subtype.val hr) i
  change (s.val i && r.val i) = X i at hh
  rw [hi, Bool.and_eq_true] at hh
  exact (s.property i hh.1).2

lemma orthoCut (c : Int → Bool) {X Y : grBoolCat.Obj} (hx : low c X) (hy : high c Y) : grBoolCat.HomZero X Y := by
  intro f
  apply Subtype.ext
  funext i
  change f.val i = false
  cases h : f.val i with
  | false => rfl
  | true => exact Bool.noConfusion ((hx i (f.property i h).1).symm.trans (hy i (f.property i h).2))

lemma truncCut (c : Int → Bool) (X : grBoolCat.Obj) : ∃ (A B : grBoolCat.Obj)
    (u : grBoolCat.Hom A X) (v : grBoolCat.Hom X B), low c A ∧ high c B ∧ grBoolCat.DistTriangle u v := by
  let A : grBoolCat.Obj := fun i => X i && c i
  let B : grBoolCat.Obj := fun i => X i && !c i
  let u : GrBoolHom A X := ⟨A, fun i h => ⟨h, ((Eq.mp (Bool.and_eq_true_eq_eq_true_and_eq_true _ _) h)).1⟩⟩
  let v : GrBoolHom X B := ⟨B, fun i h => ⟨((Eq.mp (Bool.and_eq_true_eq_eq_true_and_eq_true _ _) h)).1, h⟩⟩
  refine ⟨A,B,u,v,fun i h => ((Eq.mp (Bool.and_eq_true_eq_eq_true_and_eq_true _ _) h)).2, fun i h => by simpa using ((Eq.mp (Bool.and_eq_true_eq_eq_true_and_eq_true _ _) h)).2, ?_⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · change (A i && B i) = false
    simp [A,B, Bool.and_assoc, Bool.and_left_comm]
  · intro Q f hf
    have hp : ∀ i, f.val i = true → A i = true := by
      intro i hi
      have hx := (f.property i hi).2
      have hh := hf i
      change (f.val i && B i) = false at hh
      simp [hi, B, hx] at hh
      simp [A, hx, hh]
    refine ⟨⟨f.val, fun i hi => ⟨(f.property i hi).1,hp i hi⟩⟩, fun i => ?_⟩
    change (f.val i && A i) = f.val i
    cases hi : f.val i <;> simp [hi, hp i]
  · intro Q f hf
    have hp : ∀ i, f.val i = true → B i = true := by
      intro i hi
      have hx := (f.property i hi).1
      have hh := hf i
      change (A i && f.val i) = false at hh
      simp [hi, A, hx] at hh
      simp [B, hx, hh]
    refine ⟨⟨f.val, fun i hi => ⟨hp i hi,(f.property i hi).2⟩⟩, fun i => ?_⟩
    change (B i && f.val i) = f.val i
    cases hi : f.val i <;> simp [hi, hp i]

def wc (i : Int) : Bool := decide (0 ≤ i)
def tc (i : Int) : Bool := decide (i ≤ 0)

def weight : WeightStructure grBoolCat where
  le0 := low wc
  ge1 := high wc
  le0_retract := fun h hy i hi => hy i (retract_support h i hi)
  ge1_retract := fun h hy i hi => hy i (retract_support h i hi)
  le0_unshift := fun h i hi => by
    have hh := h (i-1) hi
    simp [wc] at hh ⊢
    omega
  ge1_shift := fun h i hi => by
    have hh := h (i+1) hi
    simp [wc] at hh ⊢
    omega
  ortho := orthoCut wc
  trunc := truncCut wc

def tstr : TStructure grBoolCat where
  le0 := low tc
  ge1 := high tc
  le0_retract := fun h hy i hi => hy i (retract_support h i hi)
  ge1_retract := fun h hy i hi => hy i (retract_support h i hi)
  le0_shift := fun h i hi => by
    have hh := h (i+1) hi
    simp [tc] at hh ⊢
    omega
  ge1_unshift := fun h i hi => by
    have hh := h (i-1) hi
    simp [tc] at hh ⊢
    omega
  ortho := orthoCut tc
  trunc := truncCut tc

lemma nonzero : grBoolCat.id grS0 ≠ grBoolCat.zero grS0 grS0 := by
  intro h
  have hh := congrFun (congrArg Subtype.val h) 0
  change true = false at hh
  cases hh

lemma shift_formula (n : Nat) (V : grBoolCat.Obj) (i : Int) : grBoolCat.shiftN n V i = V (i + n) := by
  induction n generalizing i with
  | zero => simp [PreTriangCat.shiftN]
  | succ n ih =>
    change grBoolCat.shiftN n V (i+1) = _
    rw [ih]
    congr 1
    omega

end OMA.P_mo_310057

open OMA.P_mo_310057

theorem OMA.solution : type_of% @OMA.S_mo_310057.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C W X Y hx hy n
    apply W.ortho hx.1
    induction n with
    | zero => exact hy.2
    | succ n ih => exact W.ge1_shift ih
  · intro C T X Y hx hy n
    apply T.ortho hx.1
    induction n with
    | zero => exact hy.2
    | succ n ih => exact T.ge1_unshift ih
  · intro C W X; exact characterize C W.le0 W.ge1 W.le0_retract W.ge1_retract W.ortho W.trunc X
  · intro C T X; exact characterize C T.le0 T.ge1 T.le0_retract T.ge1_retract T.ortho T.trunc X
  · intro C W
    let O : WeightStructure C.op := {
      le0 := W.ge1
      ge1 := W.le0
      le0_retract := fun ⟨s,r,h⟩ => W.ge1_retract ⟨r,s,h⟩
      ge1_retract := fun ⟨s,r,h⟩ => W.le0_retract ⟨r,s,h⟩
      le0_unshift := W.ge1_shift
      ge1_shift := W.le0_unshift
      ortho := fun hx hy => W.ortho hy hx
      trunc := fun X => by
        obtain ⟨A,B,u,v,ha,hb,ht⟩ := W.trunc X
        exact ⟨B,A,v,u,hb,ha,ht⟩ }
    exact ⟨O,rfl,rfl⟩
  · intro C S D h
    exact ⟨fun M N hm hn n => filtered C S D h M N hm hn n, fun M N hm hn n => filtered C S D h M N hm.1 hn.2 n⟩
  · refine ⟨weight,tstr,⟨?_,?_⟩,⟨?_,?_⟩,nonzero,⟨grS0,?_,?_⟩,⟨grS0,?_,?_⟩⟩
    · intro i hi; change decide (i = 0) = true at hi; simp [wc, of_decide_eq_true hi]
    · intro i hi; change decide (i+1 = 0) = true at hi; simp [wc]; simp at hi; omega
    · intro i hi; change decide (i = 0) = true at hi; simp [tc, of_decide_eq_true hi]
    · intro i hi; change decide (i-1 = 0) = true at hi; simp [tc]; simp at hi; omega
    · intro i hi; change decide (i = 0) = true at hi; simp [wc, of_decide_eq_true hi]
    · intro h; have hh := h (-1) (by decide); change false = true at hh; cases hh
    · intro i hi; change decide (i = 0) = true at hi; simp [tc, of_decide_eq_true hi]
    · intro h; have hh := h 1 (by decide); change false = true at hh; cases hh
  · refine ⟨(· = grS0), (· = grS0), ?_, ⟨HasFiltration.of_gen rfl,HasFiltration.of_gen rfl⟩, nonzero⟩
    intro X Y hx hy n
    subst X; subst Y
    intro f
    apply Subtype.ext
    funext i
    change f.val i = false
    cases hi : f.val i with
    | false => rfl
    | true =>
      have h := f.property i hi
      rw [shift_formula] at h
      change decide (i = 0) = true ∧ decide (i + (↑(n+1) : Int) = 0) = true at h
      simp at h
      omega
