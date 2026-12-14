import OMAStatements.S_mo_185535
import Mathlib

open OMA.S_mo_185535

namespace OMA.P_mo_185535

lemma az (G : AbGroup) (x : G.ty) : G.add x G.zero = x :=
  (G.add_comm _ _).trans (G.zero_add _)

lemma cancel (G : AbGroup) (a x y : G.ty)
    (h : G.add a x = G.add a y) : x = y := by
  have h' := congrArg (G.add (G.neg a)) h
  simpa only [← G.add_assoc, G.add_left_neg, G.zero_add] using h'

lemma hneg {G H : AbGroup} (f : AbHom G H) (x : G.ty) :
    f.val (G.neg x) = H.neg (f.val x) := by
  apply cancel H (f.val x)
  rw [H.add_comm (f.val x) (f.val (G.neg x)), ← f.property.2,
    G.add_left_neg, f.property.1, H.add_comm, H.add_left_neg]

lemma inject {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C)
    (e : ExactAt f g) (hz : IsZeroAb A) :
    ∀ x y, g.val x = g.val y → x = y := by
  intro x y h
  have hv : g.val (B.add (B.neg x) y) = C.zero := by
    rw [g.property.2, hneg, h, C.add_left_neg]
  obtain ⟨a, ha⟩ := e.2 _ hv
  rw [hz a, f.property.1] at ha
  apply cancel B (B.neg x)
  rw [B.add_left_neg, ← ha]

def zh (G H : AbGroup) : AbHom G H :=
  ⟨fun _ => H.zero, rfl, fun _ _ => (H.zero_add _).symm⟩

def ih (G : AbGroup) : AbHom G G :=
  ⟨id, rfl, fun _ _ => rfl⟩

def Z : AbGroup where
  ty := Int
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel

def U : AbGroup where
  ty := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun x => Subsingleton.elim _ _
  add_left_neg := fun _ => rfl

def Dg : Nat → AbGroup
  | 0 => Z
  | _ + 1 => U

def Eg : Nat → AbGroup
  | 0 => Z
  | 1 => Z
  | _ + 2 => U

def kg : ∀ s, AbHom (Dg s) (Eg (s+1))
  | 0 => ih Z
  | s+1 => zh _ _

def W : PostnikovTower where
  D := fun s _ => Dg s
  E := fun s _ => Eg s
  i0 := fun _ => ih Z
  i0Inv := fun _ => ih Z
  i0_left := fun _ _ => rfl
  i0_right := fun _ _ => rfl
  i := fun _ _ => zh _ _
  p := fun _ _ => zh _ _
  kInv := fun s _ => kg s
  exact_ip := by
    intro s t
    constructor
    · intro a; rfl
    · intro b hb
      exact ⟨(Eg (s+1)).zero, Subsingleton.elim (α := PUnit) _ _⟩
  exact_pk := by
    intro s t
    cases s with
    | zero =>
      constructor
      · intro a; rfl
      · intro b hb
        exact ⟨U.zero, hb.symm⟩
    | succ s =>
      constructor
      · intro a; rfl
      · intro b hb
        exact ⟨U.zero, Subsingleton.elim (α := PUnit) _ _⟩
  exact_ki := by
    intro s t
    cases s with
    | zero =>
      exact ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
    | succ s =>
      exact ⟨fun _ => rfl, fun b _ => ⟨U.zero, Subsingleton.elim (α := PUnit) _ _⟩⟩

def pb (T : PostnikovTower) (t : Int) :
    AbHom (T.D 1 (t+1)) (KerAb (d1 T 0 t)) := by
  let f := T.i0Inv (t+1)
  let p := T.p 0 (t+1)
  refine ⟨fun y => ⟨f.val (p.val y), ?_⟩, ?_, ?_⟩
  · change (T.kInv 0 t).val ((T.i0 (t+1)).val (f.val (p.val y))) = _
    rw [T.i0_right]
    exact (T.exact_pk 0 t).1 y
  · apply Subtype.ext
    exact (congrArg f.val p.property.1).trans f.property.1
  · intro x y
    apply Subtype.ext
    exact (congrArg f.val (p.property.2 x y)).trans (f.property.2 _ _)

end OMA.P_mo_185535

open OMA.P_mo_185535

theorem OMA.solution : type_of% @OMA.S_mo_185535.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T s t x
    cases s with
    | zero =>
      change (T.kInv 1 t).val ((T.i 0 (t+1)).val ((T.kInv 0 (t+1)).val ((T.i0 (t+1+1)).val x))) = _
      rw [(T.exact_ki 0 (t+1)).1, (T.kInv 1 t).property.1]
    | succ s =>
      change (T.kInv (s+2) t).val ((T.i (s+1) (t+1)).val ((T.kInv (s+1) (t+1)).val ((T.i s (t+1+1)).val x))) = _
      rw [(T.exact_ki (s+1) (t+1)).1, (T.kInv (s+2) t).property.1]
  · intro T N hz s hs t
    refine ⟨inject _ _ (T.exact_ip s t) (hz s hs t), ?_⟩
    have h (u : Int) : ∀ c, ∃ b, (T.p s (u+1)).val b = c :=
      fun c => (T.exact_pk s u).2 _ (hz s hs u _)
    have he : t - 1 + 1 = t := by omega
    exact Eq.mp (congrArg (fun u : Int => ∀ c : (T.D s u).ty, ∃ b, (T.p s u).val b = c) he) (h (t-1))
  · intro T t
    refine ⟨pb T t, fun y => T.i0_right _ _, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro a
        exact (T.exact_ki 0 (t+1)).1 _
      · intro b hb
        obtain ⟨y, hy⟩ := (T.exact_ki 0 (t+1)).2 b hb
        exact ⟨(T.i0Inv (t+1+1)).val y, by
          change (T.kInv 0 (t+1)).val ((T.i0 (t+1+1)).val _) = _
          rw [T.i0_right, hy]⟩
    · constructor
      · intro a
        apply Subtype.ext
        change (T.i0Inv (t+1)).val ((T.p 0 (t+1)).val ((T.i 0 (t+1)).val a)) = _
        rw [(T.exact_ip 0 (t+1)).1, (T.i0Inv (t+1)).property.1]
        rfl
      · intro b hb
        apply (T.exact_ip 0 (t+1)).2
        have h := congrArg (fun z : (KerAb (d1 T 0 t)).ty => (T.i0 (t+1)).val z.val) hb
        change (T.i0 (t+1)).val ((T.i0Inv (t+1)).val ((T.p 0 (t+1)).val b)) = (T.i0 (t+1)).val ((T.E 0 (t+1)).zero) at h
        rwa [T.i0_right, (T.i0 (t+1)).property.1] at h
    · intro z
      obtain ⟨y, hy⟩ := (T.exact_pk 0 t).2 ((T.i0 (t+1)).val z.val) z.property
      refine ⟨y, Subtype.ext ?_⟩
      change (T.i0Inv (t+1)).val ((T.p 0 (t+1)).val y) = z.val
      rw [hy, T.i0_left]
  · intro T t ht hu
    refine ⟨?_, T.exact_ip 0 (t+1), ?_⟩
    · have hzero : ∀ x, (T.kInv 0 (t+1)).val x = (T.E 1 (t+1)).zero := by
        intro x
        have h := hu ((T.i0Inv (t+1+1)).val x)
        change (T.kInv 0 (t+1)).val ((T.i0 (t+1+1)).val _) = _ at h
        rwa [T.i0_right] at h
      intro x y h
      have hxy : (T.i 0 (t+1)).val ((T.E 1 (t+1)).add ((T.E 1 (t+1)).neg x) y) = (T.D 1 (t+1)).zero := by
        rw [(T.i 0 (t+1)).property.2, hneg, h, (T.D 1 (t+1)).add_left_neg]
      obtain ⟨a, ha⟩ := (T.exact_ki 0 (t+1)).2 _ hxy
      rw [hzero] at ha
      apply cancel (T.E 1 (t+1)) ((T.E 1 (t+1)).neg x)
      rw [(T.E 1 (t+1)).add_left_neg, ← ha]
    · intro c
      apply (T.exact_pk 0 t).2
      have h := ht ((T.i0Inv (t+1)).val c)
      change (T.kInv 0 t).val ((T.i0 (t+1)).val _) = _ at h
      rwa [T.i0_right] at h
  · refine ⟨W, ?_, ?_, ?_, pb W 0, fun y => W.i0_right _ _, ?_⟩
    · intro s hs t
      cases s with
      | zero => omega
      | succ s => intro x; exact Subsingleton.elim (α := PUnit) _ _
    · exact ⟨(1 : Int), by change (1 : Int) ≠ 0; decide⟩
    · intro h
      obtain ⟨x, hx⟩ := h (1 : Int)
      change (0 : Int) = 1 at hx
      omega
    · constructor
      · intro x y _
        exact Subsingleton.elim (α := PUnit) _ _
      · intro z
        refine ⟨U.zero, Subtype.ext ?_⟩
        change (0 : Int) = z.val
        exact z.property.symm
