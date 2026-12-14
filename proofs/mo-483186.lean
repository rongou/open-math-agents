import OMAStatements.S_mo_483186
import Mathlib

open OMA.S_mo_483186

namespace OMA.P_mo_483186

abbrev dgaRing (A : DGAlg) : Ring A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Mul A.Carrier := ⟨A.mul⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : One A.Carrier := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc A.one_mul
    A.mul_one A.mul_add A.add_mul

theorem vanish (C : ShiftedAddCat) (Heart : C.Obj → Prop)
    (h : ∀ F, Heart F → ∀ f : C.Hom F (C.shift 2 F), f = C.zero F (C.shift 2 F))
    (s : ∀ X, Nonempty (HeartSplitting C Heart X)) (η : NatShift2 C) (X : C.Obj) :
    η.comp X = C.zero X (C.shift 2 X) := by
  obtain ⟨S⟩ := s X
  have H (i : Fin S.summands.length) : C.comp (η.comp X) (S.inc i) = C.zero _ _ := by
    have hz := C.shift_vanish2 (S.summands.get i).1 (S.summands.get i).2
      (h _ (S.inHeart i)) (η.comp (C.shift (S.summands.get i).1 (S.summands.get i).2))
    rw [η.naturality, hz, C.comp_zero_right]
  have aux (l : List (C.Hom X X)) (hl : ∀ f ∈ l, C.comp (η.comp X) f = C.zero _ _) :
      C.comp (η.comp X) (homSum C l) = C.zero _ _ := by
    induction l with
    | nil => exact C.comp_zero_right _
    | cons a l ih =>
      rw [homSum, C.comp_add_right, hl a (by simp), ih (fun f hf => hl f (by simp [hf])), C.zero_add]
  rw [← C.comp_id (η.comp X), ← S.decomp]
  apply aux
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  rw [← C.comp_assoc, H, C.comp_zero_left]

set_option maxHeartbeats 4000000 in
theorem cob (A : DGAlg) (φ : CC2 A) (h : isCoboundary2 A φ) : isCocycle2 A φ := by
  obtain ⟨ψ, h0, h1, h2⟩ := h
  letI := dgaRing A
  let D : A.Carrier →+ A.Carrier := AddMonoidHom.mk' A.d A.d_add
  let P : A.Carrier →+ A.Carrier := AddMonoidHom.mk' ψ.c1 ψ.c1_add
  let s (p : Int) (x : A.Carrier) := if p % 2 == 0 then x else -x
  have L (p : Int) (a b : A.Carrier) (ha : A.isDeg p a) :
      D (a * b) = D a * b + s p (a * D b) := A.leibniz p a b ha
  have DD (a : A.Carrier) : D (D a) = 0 := A.d_d a
  change φ.c0 = D ψ.c0 at h0
  change ∀ p a, A.isDeg p a → φ.c1 a = D (P a) - P (D a) + (s p (a * ψ.c0) - ψ.c0 * a) at h1
  change ∀ p q a b, A.isDeg p a → A.isDeg q b → φ.c2 a b = a * P b - P (a * b) + P a * b at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change D φ.c0 = 0
    rw [h0, DD]
  · intro p a ha
    change D (φ.c1 a) + φ.c1 (D a) - (a * φ.c0 - φ.c0 * a) = 0
    rw [h0, h1 p a ha, h1 (p+1) (D a) (A.isDeg_d _ _ ha)]
    have hp' := L p a ψ.c0 ha
    have hz : D (ψ.c0 * a) = D ψ.c0 * a - ψ.c0 * D a := L 1 ψ.c0 a ψ.c0_deg
    by_cases hp : p % 2 = 0
    · have hp1 : ¬ (p+1) % 2 = 0 := by omega
      simp only [s, beq_iff_eq, hp, hp1, if_true, if_false, map_add, map_sub, map_neg, map_zero, hp', hz, DD]
      noncomm_ring
    · have hp1 : (p+1) % 2 = 0 := by omega
      simp only [s, beq_iff_eq, hp, hp1, if_true, if_false, map_add, map_sub, map_neg, map_zero, hp', hz, DD]
      noncomm_ring
  · intro p q a b ha hb
    change D (φ.c2 a b) - φ.c2 (D a) b - s p (φ.c2 a (D b)) -
      (s p (a * φ.c1 b) - φ.c1 (a*b) + φ.c1 a*b) = 0
    rw [h2 p q a b ha hb, h2 (p+1) q (D a) b (A.isDeg_d _ _ ha) hb,
      h2 p (q+1) a (D b) ha (A.isDeg_d _ _ hb),
      h1 q b hb, h1 (p+q) (a*b) (A.isDeg_mul _ _ _ _ ha hb), h1 p a ha]
    have l1 := L p a (P b) ha
    have l2 := L p (P a) b (ψ.c1_deg _ _ ha)
    have l3 := L p a b ha
    by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
    all_goals
      have hpq : ((p+q) % 2 = 0) ↔ (p % 2 = 0 ↔ q % 2 = 0) := by omega
      simp only [s, beq_iff_eq, hp, hq, hpq, iff_self, true_iff, false_iff, not_false_eq_true, not_true_eq_false,
        if_true, if_false, map_add, map_sub, map_neg, l1, l2, l3]
      noncomm_ring
  · intro p q r a b c ha hb hc
    change a * φ.c2 b c - φ.c2 (a*b) c + φ.c2 a (b*c) - φ.c2 a b * c = 0
    rw [h2 q r b c hb hc, h2 (p+q) r (a*b) c (A.isDeg_mul _ _ _ _ ha hb) hc,
      h2 p (q+r) a (b*c) ha (A.isDeg_mul _ _ _ _ hb hc), h2 p q a b ha hb, mul_assoc]
    noncomm_ring

theorem central (A : DGAlg) (φ : Z2HH A) (p : Int) (a : A.Carrier)
    (ha : A.isDeg p a) (hd : A.d a = A.zero) :
    dgaSub A (A.mul a φ.1.c0) (A.mul φ.1.c0 a) = A.d (φ.1.c1 a) := by
  letI := dgaRing A
  let P : A.Carrier →+ A.Carrier := AddMonoidHom.mk' φ.1.c1 φ.1.c1_add
  have h := φ.2.2.1 p a ha
  change A.d (P a) + P (A.d a) - (a * φ.1.c0 - φ.1.c0 * a) = 0 at h
  change A.d a = 0 at hd
  change a * φ.1.c0 - φ.1.c0 * a = A.d (P a)
  rw [hd, map_zero, add_zero, sub_eq_zero] at h
  exact h.symm

theorem dualH (x : H2Deg dualNumDGA) : x = h2DegZero dualNumDGA := by
  induction x using Quot.ind with
  | mk x =>
    obtain ⟨a, ha, hd⟩ := x
    change (2 : Int) = 0 ∨ a = (0,0) at ha
    rcases ha with ha | rfl
    · omega
    · rfl

theorem dualC : isCocycle2 dualNumDGA dualNumCocycle2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro p a ha
    simp [dualNumDGA, dualNumCocycle2, dgaSub]
  · intro p q a b ha hb
    simp [dualNumDGA, dualNumCocycle2, dgaSub, negIfOdd]
  · intro p q r a b c ha hb hc
    apply Prod.ext <;> simp [dualNumDGA, dualNumCocycle2, dgaSub] <;> ring

theorem dualNot : ¬ isCoboundary2 dualNumDGA dualNumCocycle2 := by
  rintro ⟨ψ, _, _, h⟩
  have h' := h 0 0 (0,1) (0,1) (Or.inl rfl) (Or.inl rfl)
  have hz := ψ.c1_add (0,0) (0,0)
  have hz' := congrArg Prod.fst hz
  have hk := congrArg Prod.fst h'
  simp [dualNumDGA] at hz'
  simp [dualNumDGA, dualNumCocycle2, dgaSub] at hk
  omega

theorem intC (φ : CC2 intDGA) (_ : isCocycle2 intDGA φ) : isCoboundary2 intDGA φ := by
  have h0 : φ.c0 = (0 : Int) := φ.c0_deg.resolve_left (by decide)
  have h1 (a : Int) : φ.c1 a = (0 : Int) := (φ.c1_deg 0 a (Or.inl rfl)).resolve_left (by decide)
  let B (b : Int) : Int →+ Int := AddMonoidHom.mk' (fun a => φ.c2 a b) (fun a a' => φ.c2_add_left a a' b)
  let E : Int →+ Int := AddMonoidHom.mk' (φ.c2 (1 : Int)) (φ.c2_add_right (1 : Int))
  let t : Int := φ.c2 (1 : Int) (1 : Int)
  have H (a b : Int) : φ.c2 a b = Int.mul (Int.mul a b) t := by
    change B b a = a*b*E 1
    have J (f : Int →+ Int) (n : Int) : f n = n * f 1 := by
      simpa using (map_zsmul f n (1 : Int))
    rw [J (B b)]
    change a * E b = a * b * E 1
    rw [J E]
    ring
  let ψ : CC1 intDGA := {
    c0 := (0 : Int)
    c0_deg := Or.inr rfl
    c1 := fun a => Int.mul a t
    c1_add := fun a b => Int.add_mul a b _
    c1_deg := fun p a ha => ha.imp_right (fun h => by rw [h]; exact Int.zero_mul t) }
  refine ⟨ψ, h0, ?_, ?_⟩
  · intro p a ha
    change Int at a
    change @Eq Int (φ.c1 a) (0 - 0*t + ((if p % 2 == 0 then a * 0 else -(a * 0)) - 0 * a))
    have hh : @Eq Int (φ.c1 a) 0 := h1 a
    rw [hh]
    simp
  · intro p q a b ha hb
    change Int at a b
    change @Eq Int (φ.c2 a b) (a * (b*t) - (a*b)*t + (a*t)*b)
    exact (H a b).trans (show Int.mul (Int.mul a b) t = _ from by
      change a*b*t = a*(b*t) - a*b*t + a*t*b
      ring)

def BH (X Y : Bool) := {n : Int // X = false ∨ Y = false → n = 0}

def Bs (n : Int) (X : Bool) := if n = 2 then false else X

def BCat : ShiftedAddCat where
  Obj := Bool
  Hom := BH
  zero _ _ := ⟨0, fun _ => rfl⟩
  add f g := ⟨f.val + g.val, fun h => by rw [f.property h, g.property h]; rfl⟩
  neg f := ⟨-f.val, fun h => by rw [f.property h]; rfl⟩
  add_assoc f g h := Subtype.ext (Int.add_assoc _ _ _)
  zero_add f := Subtype.ext (Int.zero_add _)
  add_comm f g := Subtype.ext (Int.add_comm _ _)
  add_left_neg f := Subtype.ext (Int.add_left_neg _)
  id X := ⟨if X then 1 else 0, by cases X <;> simp⟩
  comp g f := ⟨g.val * f.val, by
    intro h; rcases h with h | h
    · rw [f.property (Or.inl h), mul_zero]
    · rw [g.property (Or.inr h), zero_mul]⟩
  comp_assoc h g f := Subtype.ext (Int.mul_assoc _ _ _)
  id_comp {X Y} f := by
    apply Subtype.ext
    cases Y
    · simpa using (f.property (Or.inr rfl)).symm
    · exact Int.one_mul _
  comp_id {X Y} f := by
    apply Subtype.ext
    cases X
    · simpa using (f.property (Or.inl rfl)).symm
    · exact Int.mul_one _
  comp_zero_left f := Subtype.ext (Int.zero_mul _)
  comp_zero_right g := Subtype.ext (Int.mul_zero _)
  comp_add_left g h f := Subtype.ext (Int.add_mul _ _ _)
  comp_add_right g f h := Subtype.ext (Int.mul_add _ _ _)
  shift := Bs
  shiftHom n {_ _} f := ⟨if n = 2 then 0 else f.val, by
    intro h
    by_cases hn : n = 2
    · simp [hn]
    · simpa [Bs, hn] using f.property (by simpa [Bs, hn] using h)⟩
  shiftHom_id n X := by
    apply Subtype.ext
    change (if n = 2 then 0 else if X then 1 else 0) = if Bs n X then 1 else 0
    by_cases h : n = 2 <;> simp [Bs, h]
  shiftHom_comp n {_ _ _} g f := by
    apply Subtype.ext
    change (if n = 2 then 0 else g.val*f.val) = (if n = 2 then 0 else g.val)*(if n = 2 then 0 else f.val)
    by_cases h : n = 2 <;> simp [h]
  shiftHom_zero n X Y := by
    apply Subtype.ext
    change (if n = 2 then (0 : Int) else 0) = 0
    split <;> rfl
  shift_vanish2 n F _ g := Subtype.ext (g.property (Or.inr rfl))

def ZCat : ShiftedAddCat where
  Obj := Unit
  Hom _ _ := Int
  zero _ _ := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  id _ := 1
  comp := (· * ·)
  comp_assoc := Int.mul_assoc
  id_comp := Int.one_mul
  comp_id := Int.mul_one
  comp_zero_left := Int.zero_mul
  comp_zero_right := Int.mul_zero
  comp_add_left := Int.add_mul
  comp_add_right := Int.mul_add
  shift _ X := X
  shiftHom _ {_ _} f := f
  shiftHom_id _ _ := rfl
  shiftHom_comp _ {_ _ _} _ _ := rfl
  shiftHom_zero _ _ _ := rfl
  shift_vanish2 _ _ h := h

theorem singletonSplit (C : ShiftedAddCat) (X : C.Obj)
    (i : C.Hom (C.shift 0 X) X) (j : C.Hom X (C.shift 0 X))
    (hij : C.comp i j = C.id X) :
    Nonempty (HeartSplitting C (fun _ => True) X) := by
  have hi (k : Fin [(0, X)].length) : k = 0 := by
    change Fin 1 at k
    exact Subsingleton.elim k 0
  refine ⟨{summands := [(0,X)], inHeart := fun _ => trivial, inc := ?_, proj := ?_, decomp := ?_}⟩
  · intro k
    rw [hi k]
    exact i
  · intro k
    rw [hi k]
    exact j
  · change C.add (C.comp i j) (C.zero X X) = C.id X
    rw [hij, C.add_comm, C.zero_add]

theorem pos : ∃ (C : ShiftedAddCat) (Heart : C.Obj → Prop),
    (∀ F, Heart F → ∀ f : C.Hom F (C.shift 2 F), f = C.zero F (C.shift 2 F)) ∧
    (∀ X, Nonempty (HeartSplitting C Heart X)) ∧
    (∃ (F : C.Obj) (e : C.Hom F (C.shift 1 F)), Heart F ∧ e ≠ C.zero F (C.shift 1 F)) := by
  refine ⟨BCat, fun _ => True, ?_, fun X => singletonSplit BCat X (BCat.id X) (BCat.id X) (BCat.id_comp _), ?_⟩
  · intro F _ f
    exact Subtype.ext (f.property (Or.inr rfl))
  · refine ⟨true, ⟨1, by simp [BCat, Bs]⟩, trivial, ?_⟩
    intro h
    have hh := congrArg Subtype.val h
    exact (by decide : (1 : Int) ≠ 0) hh

theorem neg : ∃ (C : ShiftedAddCat) (Heart : C.Obj → Prop),
    (∀ X, Nonempty (HeartSplitting C Heart X)) ∧
    (∃ (η : NatShift2 C) (X : C.Obj), η.comp X ≠ C.zero X (C.shift 2 X)) := by
  refine ⟨ZCat, fun _ => True, fun X => singletonSplit ZCat X (ZCat.id X) (ZCat.id X) (ZCat.id_comp _), ?_⟩
  refine ⟨⟨fun _ => (1 : Int), fun {_ _} f => by change Int at f; exact (Int.one_mul f).trans (Int.mul_one f).symm⟩, (), ?_⟩
  change (1 : Int) ≠ 0
  decide

end OMA.P_mo_483186

open OMA.P_mo_483186

theorem OMA.solution : type_of% @OMA.S_mo_483186.main :=
  ⟨vanish, ⟨cob, central, fun _ h c => h _⟩, ⟨dualH, dualC, dualNot, intC⟩, ⟨pos, neg⟩⟩

