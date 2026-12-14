import OMAStatements.S_mo_407326
import Mathlib

open OMA.S_mo_407326

namespace OMA.P_mo_407326

def diff (G : AbGroup) (x y : G.ty) := G.add x (G.neg y)
lemma az (G : AbGroup) (x : G.ty) : G.add x G.zero = x := by rw [G.add_comm, G.zero_add]
lemma dn (G : AbGroup) (x : G.ty) : diff G x x = G.zero := by
  unfold diff; rw [G.add_comm, G.add_left_neg]
lemma da (G : AbGroup) (x y : G.ty) : G.add (diff G x y) y = x := by
  unfold diff; rw [G.add_assoc, G.add_left_neg, az]
lemma de (G : AbGroup) (x y : G.ty) (h : diff G x y = G.zero) : x = y := by
  simpa [h, G.zero_add] using (da G x y).symm
lemma ad (G : AbGroup) (x y : G.ty) : diff G (G.add x y) y = x := by
  unfold diff; rw [G.add_assoc, G.add_comm y (G.neg y), G.add_left_neg, az]
lemma nz (G : AbGroup) : G.neg G.zero = G.zero := by
  simpa only [az] using G.add_left_neg G.zero
lemma dz (G : AbGroup) (x : G.ty) : diff G x G.zero = x := by
  unfold diff; rw [nz, az]
lemma mn {G H : AbGroup} (f : AbHom G H) (x : G.ty) :
    f.val (G.neg x) = H.neg (f.val x) := by
  have e : H.add (f.val (G.neg x)) (f.val x) = H.zero := by
    rw [← f.property.2, G.add_left_neg, f.property.1]
  calc
    f.val (G.neg x) = diff H (H.add (f.val (G.neg x)) (f.val x)) (f.val x) := (ad _ _ _).symm
    _ = H.neg (f.val x) := by rw [e]; exact H.zero_add _
lemma md {G H : AbGroup} (f : AbHom G H) (x y : G.ty) :
    f.val (diff G x y) = diff H (f.val x) (f.val y) := by
  unfold diff; rw [f.property.2, mn]
lemma kinj {G H : AbGroup} (f : AbHom G H)
    (h : ∀ x, f.val x = H.zero → x = G.zero) : ∀ x y, f.val x = f.val y → x = y := by
  intro x y e
  apply de G
  apply h
  rw [md, e, dn]

lemma transfer {A B C A' B' C' : AbGroup} {f : AbHom A B} {g : AbHom B C}
    {f' : AbHom A' B'} {g' : AbHom B' C'} {a : AbHom A A'} {b : AbHom B B'} {c : AbHom C C'}
    (ha : IsAbIso a) (hb : IsAbIso b) (hc : IsAbIso c)
    (hf : ∀ x, f'.val (a.val x) = b.val (f.val x))
    (hg : ∀ x, g'.val (b.val x) = c.val (g.val x))
    (he : ExactAt f' g') : ExactAt f g := by
  constructor
  · intro x
    apply hc.1
    rw [← hg, ← hf, he.1, c.property.1]
  · intro x hx
    obtain ⟨y, hy⟩ := he.2 (b.val x) (by rw [hg, hx, c.property.1])
    obtain ⟨z, hz⟩ := ha.2 y
    exact ⟨z, hb.1 _ _ (by rw [← hf, hz, hy])⟩

lemma five {A B C D E A' B' C' D' E' : AbGroup}
    {f : AbHom A B} {g : AbHom B C} {h : AbHom C D} {i : AbHom D E}
    {f' : AbHom A' B'} {g' : AbHom B' C'} {h' : AbHom C' D'} {i' : AbHom D' E'}
    {a : AbHom A A'} {b : AbHom B B'} {c : AbHom C C'} {d : AbHom D D'} {e : AbHom E E'}
    (ha : IsAbIso a) (hb : IsAbIso b) (hd : IsAbIso d) (he : IsAbIso e)
    (hf : ∀ x, f'.val (a.val x) = b.val (f.val x))
    (hg : ∀ x, g'.val (b.val x) = c.val (g.val x))
    (hh : ∀ x, h'.val (c.val x) = d.val (h.val x))
    (hi : ∀ x, i'.val (d.val x) = e.val (i.val x))
    (t1 : ExactAt f g) (t2 : ExactAt g h) (t3 : ExactAt h i)
    (u1 : ExactAt f' g') (u2 : ExactAt g' h') (u3 : ExactAt h' i') : IsAbIso c := by
  constructor
  · apply kinj
    intro x hx
    have hx' : h.val x = D.zero := hd.1 _ _ (by rw [← hh, hx, h'.property.1, d.property.1])
    obtain ⟨y, rfl⟩ := t2.2 x hx'
    obtain ⟨z, hz⟩ := u1.2 (b.val y) (by rw [hg, hx])
    obtain ⟨w, hw⟩ := ha.2 z
    have eq : f.val w = y := hb.1 _ _ (by rw [← hf, hw, hz])
    rw [← eq, t1.1]
  · intro x
    obtain ⟨y, hy⟩ := hd.2 (h'.val x)
    have hy' : i.val y = E.zero := he.1 _ _ (by rw [← hi, hy, u3.1, e.property.1])
    obtain ⟨z, hz⟩ := t3.2 y hy'
    have hk : h'.val (diff C' x (c.val z)) = D'.zero := by rw [md, hh, hz, hy, dn]
    obtain ⟨w, hw⟩ := u2.2 _ hk
    obtain ⟨v, hv⟩ := hb.2 w
    refine ⟨C.add (g.val v) z, ?_⟩
    rw [c.property.2, ← hg, hv, hw, da]

lemma part1 (T U : GradedTheory) (k : TheoryComparison T U) (hu : IsExactTheory U)
    (hp : ∀ n, IsAbIso (k.comp FinCW.pt n)) :
    (∀ X n, IsAbIso (k.comp X n)) ↔ IsExactTheory T := by
  constructor
  · intro H X Y n
    exact ⟨transfer (H X n) (H Y n) (H (.cofib X Y) n) (k.comm_f X Y n) (k.comm_g X Y n) (hu X Y n).1,
      transfer (H Y n) (H (.cofib X Y) n) (H X (n-1)) (k.comm_g X Y n) (k.comm_d X Y n) (hu X Y n).2.1,
      transfer (H (.cofib X Y) n) (H X (n-1)) (H Y (n-1)) (k.comm_d X Y n) (k.comm_f X Y (n-1)) (hu X Y n).2.2⟩
  · intro ht X
    induction X with
    | pt => exact hp
    | shift l X ih =>
      intro n
      constructor
      · intro x y eq
        apply (T.shiftMap_iso X l n).1
        apply (ih (n-l)).1
        rw [← k.comm_shift, ← k.comm_shift, eq]
      · intro y
        obtain ⟨z, hz⟩ := (ih (n-l)).2 ((U.shiftMap X l n).val y)
        obtain ⟨x, hx⟩ := (T.shiftMap_iso X l n).2 z
        exact ⟨x, (U.shiftMap_iso X l n).1 _ _ (by rw [k.comm_shift, hx, hz])⟩
    | cofib X Y hx hy =>
      intro n
      exact five (hx n) (hy n) (hx (n-1)) (hy (n-1)) (k.comm_f X Y n) (k.comm_g X Y n)
        (k.comm_d X Y n) (k.comm_f X Y (n-1)) (ht X Y n).1 (ht X Y n).2.1 (ht X Y n).2.2
        (hu X Y n).1 (hu X Y n).2.1 (hu X Y n).2.2

def mk (G : AbGroup) (x : G.ty) : (Mod2Ab G).ty := Quotient.mk (mod2Setoid G) x

lemma qe {G : AbGroup} {x y : G.ty} :
    mk G x = mk G y ↔ ∃ w, diff G x y = G.add w w := ⟨Quotient.exact, @Quotient.sound G.ty (mod2Setoid G) x y⟩

lemma part2 {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C)
    (hs : ShortExact f g) (ht : IsTwoTorsionFree C) : ShortExact (mod2Map f) (mod2Map g) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b eq
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        change mk B (f.val a) = mk B (f.val b) at eq
        obtain ⟨w, hw⟩ := qe.mp eq
        have hg : g.val w = C.zero := ht _ (by
          rw [← g.property.2, ← hw, md, hs.2.1.1, hs.2.1.1, dn])
        obtain ⟨v, hv⟩ := hs.2.1.2 w hg
        apply qe.mpr
        exact ⟨v, hs.1 _ _ (by rw [md, f.property.2, hv, hw])⟩
  · intro a
    induction a using Quotient.inductionOn with | _ a =>
      change mk C (g.val (f.val a)) = mk C C.zero
      rw [hs.2.1.1]
  · intro b hb
    induction b using Quotient.inductionOn with | _ b =>
      change mk C (g.val b) = mk C C.zero at hb
      obtain ⟨w, hw⟩ := qe.mp hb
      rw [dz] at hw
      obtain ⟨v, hv⟩ := hs.2.2 w
      have h : g.val (diff B b (B.add v v)) = C.zero := by rw [md, g.property.2, hv, hw, dn]
      obtain ⟨a, ha⟩ := hs.2.1.2 _ h
      refine ⟨mk A a, ?_⟩
      change mk B (f.val a) = mk B b
      symm
      apply qe.mpr
      refine ⟨v, ?_⟩
      have e := da B b (B.add v v)
      rw [← ha, B.add_comm] at e
      rw [← e, ad]
  · intro c
    induction c using Quotient.inductionOn with | _ c =>
      obtain ⟨b, rfl⟩ := hs.2.2 c
      exact ⟨mk B b, rfl⟩

def twice : AbHom IntAb IntAb := ⟨fun (x : Int) => x+x, rfl, by intro x y; change Int at x y; change x+y+(x+y) = x+x+(y+y); omega⟩
def parity : AbHom IntAb Z2Ab := ⟨fun (x : Int) => decide (x % 2 = 1), rfl, by
  intro x y
  change Int at x y
  change decide ((x+y)%2=1) = xor (decide (x%2=1)) (decide (y%2=1))
  by_cases hx : x%2=1 <;> by_cases hy : y%2=1 <;> simp [hx,hy] <;> omega⟩
lemma part3 : ∃ (f : AbHom IntAb IntAb) (g : AbHom IntAb Z2Ab),
      ShortExact f g ∧ ¬ ShortExact (mod2Map f) (mod2Map g) := by
  refine ⟨twice, parity, ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y h
    change Int at x y
    change x+x=y+y at h
    change @Eq Int x y
    omega
  · intro x
    change Int at x
    change decide ((x+x)%2=1) = false
    simp; omega
  · intro x hx
    change Int at x
    change decide (x%2=1) = false at hx
    simp at hx
    refine ⟨x/2, ?_⟩
    change x/2+x/2=x
    omega
  · intro x
    cases x
    · exact ⟨(0 : Int), rfl⟩
    · exact ⟨(1 : Int), rfl⟩
  · intro h
    have e : mk IntAb (twice.val (1 : Int)) = mk IntAb (twice.val (0 : Int)) := qe.mpr ⟨(1 : Int), rfl⟩
    have e' := h.1 (mk IntAb (1 : Int)) (mk IntAb (0 : Int)) e
    obtain ⟨w, hw⟩ := qe.mp e'
    change Int at w
    change 1 + -0 = w+w at hw
    omega

def trivialAb : AbGroup := ⟨PUnit, PUnit.unit, fun _ _ => PUnit.unit, fun _ => PUnit.unit,
  by intros; rfl, by intros; rfl, by intro x; cases x; rfl, by intros; rfl⟩
def zeroMap (G H : AbGroup) : AbHom G H := ⟨fun _ => H.zero, rfl, fun _ _ => (H.zero_add _).symm⟩
def idMap (G : AbGroup) : AbHom G G := ⟨id, rfl, fun _ _ => rfl⟩
def V : FinCW → AbGroup
  | .pt => trivialAb
  | .shift _ X => V X
  | .cofib _ _ => Z2Ab
def T0 : GradedTheory where
  val := fun X _ => V X
  shiftMap := fun X _ _ => idMap (V X)
  shiftMap_iso := fun _ _ _ => ⟨fun _ _ e => e, fun y => ⟨y,rfl⟩⟩
  cofib_f := fun X Y _ => zeroMap (V X) (V Y)
  cofib_g := fun X Y _ => zeroMap (V Y) (V (.cofib X Y))
  cofib_d := fun X Y _ => zeroMap (V (.cofib X Y)) (V X)
def U0 : GradedTheory where
  val := fun _ _ => trivialAb
  shiftMap := fun _ _ _ => idMap trivialAb
  shiftMap_iso := fun _ _ _ => ⟨fun _ _ e => e, fun y => ⟨y,rfl⟩⟩
  cofib_f := fun _ _ _ => zeroMap trivialAb trivialAb
  cofib_g := fun _ _ _ => zeroMap trivialAb trivialAb
  cofib_d := fun _ _ _ => zeroMap trivialAb trivialAb
def K0 : TheoryComparison T0 U0 :=
  ⟨fun X _ => zeroMap (V X) trivialAb, by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

lemma part4 : ∃ (T U : GradedTheory) (k : TheoryComparison T U),
      IsExactTheory U ∧ (∀ n, IsAbIso (k.comp .pt n)) ∧
      ¬ IsExactTheory T ∧ ¬ IsAbIso (k.comp (.cofib .pt .pt) 1) := by
  refine ⟨T0, U0, K0, ?_, ?_, ?_, ?_⟩
  · intro X Y n
    repeat' constructor
    all_goals first | intros; rfl | intro b _; exact ⟨PUnit.unit, by cases b; rfl⟩
  · intro n
    exact ⟨fun x y _ => by cases x; cases y; rfl, fun y => ⟨PUnit.unit, by cases y; rfl⟩⟩
  · intro h
    obtain ⟨x, hx⟩ := (h .pt .pt 1).2.1.2 true rfl
    change false = true at hx
    cases hx
  · intro h
    have e := h.1 false true rfl
    change false = true at e
    cases e

end OMA.P_mo_407326

open OMA.P_mo_407326

theorem OMA.solution : type_of% @OMA.S_mo_407326.main := ⟨part1, part2, part3, part4⟩
