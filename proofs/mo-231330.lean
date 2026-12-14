import OMAStatements.S_mo_231330
import Mathlib

-- Problem: mo-231330
-- Upstream: https://mathoverflow.net/questions/231330
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H231330
open OMA.S_mo_231330

def natC {K : Type} (F : FieldData K) : Nat → K
  | 0 => F.zero
  | 1 => F.one
  | n+2 => F.add (natC F (n+1)) F.one

def intC {K : Type} (F : FieldData K) : Int → K
  | Int.ofNat n => natC F n
  | Int.negSucc n => F.neg (natC F (n+1))

def powC {K : Type} (F : FieldData K) (a : K) : Nat → K
  | 0 => F.one
  | n+1 => F.mul (powC F a n) a

theorem add_zero' {K : Type} (F : FieldData K) (x : K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

theorem mul_one' {K : Type} (F : FieldData K) (x : K) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib' {K : Type} (F : FieldData K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero' {K : Type} (F : FieldData K) (x : K) : F.mul x F.zero = F.zero := by
  have h0 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.mul x F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun t => F.add t (F.neg (F.mul x F.zero))) h0
  rw [F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
  exact h2

theorem zero_mul' {K : Type} (F : FieldData K) (x : K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm]; exact mul_zero' F x

theorem neg_eq' {K : Type} (F : FieldData K) {x y : K} (h : F.add x y = F.zero) :
    F.neg x = y := by
  have e : F.add (F.neg x) x = F.zero := by rw [F.add_comm]; exact F.add_neg x
  calc F.neg x = F.add (F.neg x) F.zero := (add_zero' F _).symm
    _ = F.add (F.neg x) (F.add x y) := by rw [h]
    _ = F.add (F.add (F.neg x) x) y := (F.add_assoc _ _ _).symm
    _ = y := by rw [e, F.zero_add]

theorem neg_neg' {K : Type} (F : FieldData K) (x : K) : F.neg (F.neg x) = x :=
  neg_eq' F (by rw [F.add_comm]; exact F.add_neg x)

theorem neg_zero' {K : Type} (F : FieldData K) : F.neg F.zero = F.zero :=
  neg_eq' F (F.zero_add _)

theorem neg_mul' {K : Type} (F : FieldData K) (x a : K) :
    F.neg (F.mul x a) = F.mul (F.neg x) a :=
  neg_eq' F (by rw [← right_distrib', F.add_neg, zero_mul'])

def gr {K : Type} (F : FieldData K) : Lean.Grind.CommRing K where
  add := F.add
  mul := F.mul
  natCast := ⟨natC F⟩
  ofNat n := ⟨natC F n⟩
  nsmul := ⟨fun n a => F.mul (natC F n) a⟩
  npow := ⟨fun a n => powC F a n⟩
  neg := F.neg
  sub := FieldData.sub F
  intCast := ⟨intC F⟩
  zsmul := ⟨fun i a => F.mul (intC F i) a⟩
  add_zero := add_zero' F
  add_comm := F.add_comm
  add_assoc := F.add_assoc
  mul_assoc := F.mul_assoc
  mul_one := mul_one' F
  one_mul := F.one_mul
  left_distrib := F.left_distrib
  right_distrib := right_distrib' F
  zero_mul := zero_mul' F
  mul_zero := mul_zero' F
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ a := by
    cases a with
    | zero => exact (F.zero_add F.one).symm
    | succ n => rfl
  neg_add_cancel a := by
    show F.add (F.neg a) a = F.zero
    rw [F.add_comm]; exact F.add_neg a
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    rcases i with (_ | n) | n
    · show F.mul (natC F 0) a = F.neg (F.mul (natC F 0) a)
      rw [show natC F 0 = F.zero from rfl, zero_mul', neg_zero']
    · show F.mul (F.neg (natC F (n+1))) a = F.neg (F.mul (natC F (n+1)) a)
      rw [neg_mul']
    · show F.mul (natC F (n+1)) a = F.neg (F.mul (F.neg (natC F (n+1))) a)
      rw [← neg_mul', neg_neg']
  intCast_neg i := by
    rcases i with (_ | n) | n
    · show F.zero = F.neg F.zero
      rw [neg_zero']
    · rfl
    · show natC F (n+1) = F.neg (F.neg (natC F (n+1)))
      rw [neg_neg']
  mul_comm := F.mul_comm

theorem pair_eq {α β : Type} {a c : α} {b d : β} (h1 : a = c) (h2 : b = d) :
    (a, b) = (c, d) := by rw [h1, h2]

theorem iso_symm {Obj : Type} (C : GroupoidData Obj) {x y : Obj} (h : ObjIso C x y) :
    ObjIso C y x := by
  obtain ⟨f⟩ := h; exact Nonempty.intro (C.inv f)

theorem iso_trans {Obj : Type} (C : GroupoidData Obj) {x y z : Obj} (h : ObjIso C x y)
    (h' : ObjIso C y z) : ObjIso C x z := by
  obtain ⟨f⟩ := h; obtain ⟨g⟩ := h'; exact Nonempty.intro (C.comp f g)

theorem cancel1 {Obj : Type} (C : GroupoidData Obj) {x y z : Obj} (k : C.Hom x y)
    (u : C.Hom y z) : C.comp (C.inv k) (C.comp k u) = u := by
  rw [← C.comp_assoc, C.inv_comp, C.id_comp]

theorem cancel2 {Obj : Type} (C : GroupoidData Obj) {x y z : Obj} (k : C.Hom x y)
    (u : C.Hom x z) : C.comp k (C.comp (C.inv k) u) = u := by
  rw [← C.comp_assoc, C.comp_inv, C.id_comp]

theorem iso_abel {Obj : Type} (C : GroupoidData Obj) {x y : Obj} (h : ObjIso C x y)
    (hx : HasAbelianAut C x) : HasAbelianAut C y := by
  obtain ⟨k⟩ := h
  unfold HasAbelianAut at hx ⊢
  intro f g
  have e := hx (C.comp (C.comp k f) (C.inv k)) (C.comp (C.comp k g) (C.inv k))
  have e2 := congrArg (fun t => C.comp (C.comp (C.inv k) t) k) e
  simp only [C.comp_assoc, cancel1, cancel2, C.inv_comp, C.comp_id, C.comp_inv] at e2
  exact e2

theorem isoE {Obj1 Obj2 : Type} {C1 : GroupoidData Obj1} {C2 : GroupoidData Obj2}
    (E : GroupoidEquiv C1 C2) (x y : Obj1) :
    ObjIso C1 x y ↔ ObjIso C2 (E.functor.obj x) (E.functor.obj y) := by
  constructor
  · intro h; obtain ⟨f⟩ := h; exact Nonempty.intro (E.functor.map f)
  · intro h; obtain ⟨g⟩ := h; obtain ⟨f, _⟩ := E.full g; exact Nonempty.intro f

theorem part1 {Obj1 Obj2 : Type} (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2)
    (E : GroupoidEquiv C1 C2) :
      (HasExactlyTwoObjs C1 ↔ HasExactlyTwoObjs C2) ∧
      (∀ x : Obj1,
        (HasTrivialAut C1 x ↔ HasTrivialAut C2 (E.functor.obj x)) ∧
        (HasAbelianAut C1 x ↔ HasAbelianAut C2 (E.functor.obj x)) ∧
        (HasOrderTwoAut C1 x ↔ HasOrderTwoAut C2 (E.functor.obj x))) := by
  unfold HasExactlyTwoObjs HasTrivialAut HasAbelianAut HasOrderTwoAut
  refine ⟨⟨?_, ?_⟩, fun x => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨x0, x1, hn, hc⟩
    refine ⟨E.functor.obj x0, E.functor.obj x1, fun h => hn ((isoE E x0 x1).2 h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := E.essSurj y
    rcases hc x with h | h
    · exact Or.inl (iso_trans C2 (iso_symm C2 hx) ((isoE E x x0).1 h))
    · exact Or.inr (iso_trans C2 (iso_symm C2 hx) ((isoE E x x1).1 h))
  · rintro ⟨y0, y1, hn, hc⟩
    obtain ⟨x0, h0⟩ := E.essSurj y0
    obtain ⟨x1, h1⟩ := E.essSurj y1
    refine ⟨x0, x1, fun h => hn (iso_trans C2 (iso_symm C2 h0)
      (iso_trans C2 ((isoE E x0 x1).1 h) h1)), fun x => ?_⟩
    rcases hc (E.functor.obj x) with h | h
    · exact Or.inl ((isoE E x x0).2 (iso_trans C2 h (iso_symm C2 h0)))
    · exact Or.inr ((isoE E x x1).2 (iso_trans C2 h (iso_symm C2 h1)))
  · intro hT g
    obtain ⟨f, rfl⟩ := E.full g
    rw [hT f, E.functor.map_id]
  · intro hT f
    apply E.faithful
    rw [hT (E.functor.map f), E.functor.map_id]
  · intro hA g1 g2
    obtain ⟨f1, rfl⟩ := E.full g1
    obtain ⟨f2, rfl⟩ := E.full g2
    rw [← E.functor.map_comp, ← E.functor.map_comp, hA f1 f2]
  · intro hA f g
    apply E.faithful
    rw [E.functor.map_comp, E.functor.map_comp, hA]
  · rintro ⟨f, hne, hff⟩
    refine ⟨E.functor.map f, fun h => hne (E.faithful _ _ (by rw [h, E.functor.map_id])), ?_⟩
    rw [← E.functor.map_comp, hff, E.functor.map_id]
  · rintro ⟨g, hne, hgg⟩
    obtain ⟨f, rfl⟩ := E.full g
    refine ⟨f, fun h => hne (by rw [h, E.functor.map_id]), E.faithful _ _ ?_⟩
    rw [E.functor.map_comp, hgg, E.functor.map_id]

theorem ne_T {Obj1 Obj2 : Type} (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2)
    (h1 : ∃ x, HasTrivialAut C1 x) (h2 : ∀ y, ¬ HasTrivialAut C2 y) :
    ¬ Nonempty (GroupoidEquiv C1 C2) := by
  rintro ⟨E⟩; obtain ⟨x, hx⟩ := h1; exact h2 _ (((part1 C1 C2 E).2 x).1.1 hx)

theorem ne_O {Obj1 Obj2 : Type} (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2)
    (h1 : ∃ x, HasOrderTwoAut C1 x) (h2 : ∀ y, ¬ HasOrderTwoAut C2 y) :
    ¬ Nonempty (GroupoidEquiv C1 C2) := by
  rintro ⟨E⟩; obtain ⟨x, hx⟩ := h1; exact h2 _ (((part1 C1 C2 E).2 x).2.2.1 hx)

theorem ne_A {Obj1 Obj2 : Type} (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2)
    (h1 : ∃ x, ¬ HasAbelianAut C1 x) (h2 : ∀ y, HasAbelianAut C2 y) :
    ¬ Nonempty (GroupoidEquiv C1 C2) := by
  rintro ⟨E⟩; obtain ⟨x, hx⟩ := h1; exact hx (((part1 C1 C2 E).2 x).2.1.2 (h2 _))

theorem ne_Arev {Obj1 Obj2 : Type} (C1 : GroupoidData Obj1) (C2 : GroupoidData Obj2)
    (h1 : ∀ x, HasAbelianAut C1 x) (h2 : ∃ y, ¬ HasAbelianAut C2 y) :
    ¬ Nonempty (GroupoidEquiv C1 C2) := by
  rintro ⟨E⟩; obtain ⟨y, hy⟩ := h2; obtain ⟨x, hx⟩ := E.essSurj y
  exact hy (iso_abel C2 hx (((part1 C1 C2 E).2 x).2.1.1 (h1 x)))

theorem bg1 {G : Type} (grp : GroupData G) : HasExactlyOneObj (BG grp) := by
  unfold HasExactlyOneObj ObjIso
  exact ⟨(), fun _ => Nonempty.intro (show G from grp.e)⟩

theorem bg2 {G1 G2 : Type} (g1 : GroupData G1) (g2 : GroupData G2) :
    HasExactlyTwoObjs (BG_disjoint g1 g2) := by
  unfold HasExactlyTwoObjs ObjIso
  refine ⟨false, true, ?_, ?_⟩
  · intro h; obtain ⟨f⟩ := h; exact (show Empty from f).elim
  · intro x; cases x
    · exact Or.inl (Nonempty.intro (show G1 from g1.e))
    · exact Or.inr (Nonempty.intro (show G2 from g2.e))

inductive T3 where
  | a0 | a1 | a2

def t3add : T3 → T3 → T3
  | .a0, y => y
  | .a1, .a0 => .a1
  | .a1, .a1 => .a2
  | .a1, .a2 => .a0
  | .a2, .a0 => .a2
  | .a2, .a1 => .a0
  | .a2, .a2 => .a1

def t3mul : T3 → T3 → T3
  | .a0, _ => .a0
  | .a1, y => y
  | .a2, .a0 => .a0
  | .a2, .a1 => .a2
  | .a2, .a2 => .a1

def t3neg : T3 → T3
  | .a0 => .a0
  | .a1 => .a2
  | .a2 => .a1

def t3F : FieldData T3 where
  zero := .a0
  one := .a1
  add := t3add
  neg := t3neg
  mul := t3mul
  inv := fun x => x
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  zero_add x := by cases x <;> rfl
  add_neg x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  one_mul x := by cases x <;> rfl
  left_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_inv x hx := by cases x <;> first | rfl | exact absurd rfl hx
  one_ne_zero := fun h => by cases h
  two_ne_zero := fun h => by cases h
  eq_or_ne x y := Classical.em _

theorem ah_eq {G X : Type} {grp : GroupData G} {A : GroupAction grp X} {x y : X}
    (f1 f2 : ActionHom A x y) (h : f1.g = f2.g) : f1 = f2 := by
  cases f1; cases f2; dsimp only at h; subst h; rfl

theorem gm_eq {K : Type} {F : FieldData K} (u v : GmElem F) (h : u.val = v.val) : u = v := by
  cases u; cases v; dsimp only at h; subst h; rfl

theorem gl2_ext {K : Type} {F : FieldData K} {M N : GL2Elem F} (h1 : M.a = N.a) (h2 : M.b = N.b)
    (h3 : M.c = N.c) (h4 : M.d = N.d) : M = N := by
  cases M; cases N
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

def ginvd {K : Type} (F : FieldData K) (M : GL2Elem F) : K :=
  F.inv (F.sub (F.mul M.a M.d) (F.mul M.b M.c))

theorem ginvd_spec {K : Type} (F : FieldData K) (M : GL2Elem F) :
    F.mul (F.sub (F.mul M.a M.d) (F.mul M.b M.c)) (ginvd F M) = F.one :=
  F.mul_inv _ M.det_ne_zero

def gmul {K : Type} (F : FieldData K) (M N : GL2Elem F) : GL2Elem F where
  a := F.add (F.mul M.a N.a) (F.mul M.b N.c)
  b := F.add (F.mul M.a N.b) (F.mul M.b N.d)
  c := F.add (F.mul M.c N.a) (F.mul M.d N.c)
  d := F.add (F.mul M.c N.b) (F.mul M.d N.d)
  det_ne_zero := by
    have h1 := ginvd_spec F M
    have h2 := ginvd_spec F N
    letI := gr F
    have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
    have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
    have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
    have eZ : F.zero = 0 := rfl
    have eO : F.one = 1 := rfl
    have h10 : (1 : K) ≠ 0 := F.one_ne_zero
    simp only [FieldData.sub, eA, eM, eN, eZ, eO] at h1 h2 ⊢
    intro h
    grind

def ginv {K : Type} (F : FieldData K) (M : GL2Elem F) : GL2Elem F where
  a := F.mul M.d (ginvd F M)
  b := F.neg (F.mul M.b (ginvd F M))
  c := F.neg (F.mul M.c (ginvd F M))
  d := F.mul M.a (ginvd F M)
  det_ne_zero := by
    have h1 := ginvd_spec F M
    letI := gr F
    have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
    have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
    have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
    have eZ : F.zero = 0 := rfl
    have eO : F.one = 1 := rfl
    have h10 : (1 : K) ≠ 0 := F.one_ne_zero
    simp only [FieldData.sub, eA, eM, eN, eZ, eO] at h1 ⊢
    intro h
    grind

theorem gl2e {K : Type} (F : FieldData K) :
    F.sub (F.mul F.one F.one) (F.mul F.zero F.zero) ≠ F.zero := by
  rw [FieldData.sub, mul_one', mul_zero', neg_zero', add_zero']
  exact F.one_ne_zero

theorem gmul_assoc {K : Type} (F : FieldData K) (A B C : GL2Elem F) :
    gmul F (gmul F A B) C = gmul F A (gmul F B C) := by
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  apply gl2_ext <;> simp only [gmul, eA, eM] <;> grind

theorem gmul_e_left {K : Type} (F : FieldData K) (A : GL2Elem F) :
    gmul F ⟨F.one, F.zero, F.zero, F.one, gl2e F⟩ A = A := by
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  apply gl2_ext <;> simp only [gmul, eA, eM, eZ, eO] <;> grind

theorem gmul_e_right {K : Type} (F : FieldData K) (A : GL2Elem F) :
    gmul F A ⟨F.one, F.zero, F.zero, F.one, gl2e F⟩ = A := by
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  apply gl2_ext <;> simp only [gmul, eA, eM, eZ, eO] <;> grind

theorem ginv_left {K : Type} (F : FieldData K) (A : GL2Elem F) :
    gmul F (ginv F A) A = ⟨F.one, F.zero, F.zero, F.one, gl2e F⟩ := by
  have h1 := ginvd_spec F A
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  simp only [FieldData.sub, eA, eM, eN, eZ, eO] at h1
  apply gl2_ext <;> simp only [gmul, ginv, eA, eM, eN, eZ, eO] <;> grind

theorem ginv_right {K : Type} (F : FieldData K) (A : GL2Elem F) :
    gmul F A (ginv F A) = ⟨F.one, F.zero, F.zero, F.one, gl2e F⟩ := by
  have h1 := ginvd_spec F A
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  simp only [FieldData.sub, eA, eM, eN, eZ, eO] at h1
  apply gl2_ext <;> simp only [gmul, ginv, eA, eM, eN, eZ, eO] <;> grind

def gl2 {K : Type} (F : FieldData K) : GL2GroupData F where
  grp := {
    e := ⟨F.one, F.zero, F.zero, F.one, gl2e F⟩
    op := gmul F
    inv := ginv F
    op_assoc := gmul_assoc F
    e_op := gmul_e_left F
    op_e := gmul_e_right F
    inv_op := ginv_left F
    op_inv := ginv_right F }
  e_eq := rfl
  op_eq := fun _ _ => by intro p; exact ⟨rfl, rfl, rfl, rfl⟩

theorem a1_two {K : Type} (F : FieldData K) : HasExactlyTwoObjs (Stack_A1_Gm F) := by
  unfold HasExactlyTwoObjs ObjIso
  refine ⟨F.one, F.zero, ?_, ?_⟩
  · intro h
    obtain ⟨f⟩ := h
    obtain ⟨u, hu⟩ := f
    change F.mul u.val F.one = F.zero at hu
    rw [mul_one'] at hu
    exact u.ne_zero hu
  · intro x
    rcases F.eq_or_ne x F.zero with hx | hx
    · right; subst hx; exact Nonempty.intro ((Stack_A1_Gm F).id F.zero)
    · left
      exact Nonempty.intro (ActionHom.mk (A := A1_Gm_Action F) ((GmGroup F).inv ⟨x, hx⟩) (by
        show F.mul (F.inv x) x = F.one
        rw [F.mul_comm]; exact F.mul_inv x hx))

theorem a1_T {K : Type} (F : FieldData K) : HasTrivialAut (Stack_A1_Gm F) F.one := by
  unfold HasTrivialAut
  intro f
  obtain ⟨u, hu⟩ := f
  change F.mul u.val F.one = F.one at hu
  rw [mul_one'] at hu
  apply ah_eq
  exact gm_eq _ _ hu

theorem a1_A {K : Type} (F : FieldData K) (x : K) : HasAbelianAut (Stack_A1_Gm F) x := by
  unfold HasAbelianAut
  intro f g
  apply ah_eq
  apply gm_eq
  exact F.mul_comm _ _

theorem a1_O {K : Type} (F : FieldData K) : HasOrderTwoAut (Stack_A1_Gm F) F.zero := by
  unfold HasOrderTwoAut
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  have h10 : (1 : K) ≠ 0 := F.one_ne_zero
  have h20 : (1 + 1 : K) ≠ 0 := F.two_ne_zero
  have hne : F.neg F.one ≠ F.zero := by
    intro h; apply F.one_ne_zero; rw [← neg_neg' F F.one, h, neg_zero']
  refine ⟨ActionHom.mk (A := A1_Gm_Action F) ⟨F.neg F.one, hne⟩ (mul_zero' F _), ?_, ?_⟩
  · intro h
    have h2 := congrArg (fun f : ActionHom (A1_Gm_Action F) F.zero F.zero => f.g.val) h
    change F.neg F.one = F.one at h2
    have h3 := F.add_neg F.one
    rw [h2] at h3
    exact F.two_ne_zero h3
  · apply ah_eq
    apply gm_eq
    show F.mul (F.neg F.one) (F.neg F.one) = F.one
    rw [← neg_mul', F.one_mul, neg_neg']

theorem p1_two {K : Type} (F : FieldData K) : HasExactlyTwoObjs (Stack_P1_Ga F) := by
  unfold HasExactlyTwoObjs ObjIso
  refine ⟨P1.affine F.zero, P1.infty, ?_, ?_⟩
  · intro h; obtain ⟨f⟩ := h; obtain ⟨t, ht⟩ := f
    change P1.affine (F.add t F.zero) = P1.infty at ht
    cases ht
  · intro x
    cases x with
    | affine y =>
      left
      exact Nonempty.intro (ActionHom.mk (A := P1_Ga_Action F) (F.neg y) (by
        show P1.affine (F.add (F.neg y) y) = P1.affine F.zero
        rw [F.add_comm, F.add_neg]))
    | infty => right; exact Nonempty.intro ((Stack_P1_Ga F).id P1.infty)

theorem p1_T {K : Type} (F : FieldData K) : HasTrivialAut (Stack_P1_Ga F) (P1.affine F.zero) := by
  unfold HasTrivialAut
  intro f
  obtain ⟨t, ht⟩ := f
  change P1.affine (F.add t F.zero) = P1.affine F.zero at ht
  have h := P1.affine.inj ht
  rw [add_zero'] at h
  apply ah_eq
  exact h

theorem p1_A {K : Type} (F : FieldData K) (x : P1 K) : HasAbelianAut (Stack_P1_Ga F) x := by
  unfold HasAbelianAut
  intro f g
  apply ah_eq
  exact F.add_comm _ _

theorem p1_noO {K : Type} (F : FieldData K) (y : P1 K) : ¬ HasOrderTwoAut (Stack_P1_Ga F) y := by
  unfold HasOrderTwoAut
  rintro ⟨f, hne, hff⟩
  obtain ⟨t, ht⟩ := f
  have tne : t ≠ F.zero := by
    intro h0; apply hne; apply ah_eq; exact h0
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  have h20 : (1 + 1 : K) ≠ 0 := F.two_ne_zero
  cases y with
  | affine z =>
    change P1.affine (F.add t z) = P1.affine z at ht
    have h := P1.affine.inj ht
    apply tne
    simp only [eA, eZ] at h ⊢
    grind
  | infty =>
    have h2 := congrArg (fun f : ActionHom (P1_Ga_Action F) P1.infty P1.infty => f.g) hff
    change F.add t t = F.zero at h2
    have hi := F.mul_inv t tne
    simp only [eA, eM, eZ, eO] at h2 hi
    grind

theorem a2_two {K : Type} (F : FieldData K) : HasExactlyTwoObjs (Stack_A2_GL2 F (gl2 F)) := by
  unfold HasExactlyTwoObjs ObjIso
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  have h10 : (1 : K) ≠ 0 := F.one_ne_zero
  refine ⟨(F.one, F.zero), (F.zero, F.zero), ?_, ?_⟩
  · intro h; obtain ⟨f⟩ := h; obtain ⟨M, hM⟩ := f
    change (F.add (F.mul M.a F.one) (F.mul M.b F.zero),
      F.add (F.mul M.c F.one) (F.mul M.d F.zero)) = (F.zero, F.zero) at hM
    have h1 : F.add (F.mul M.a F.one) (F.mul M.b F.zero) = F.zero := congrArg Prod.fst hM
    have h2 : F.add (F.mul M.c F.one) (F.mul M.d F.zero) = F.zero := congrArg Prod.snd hM
    have h3 := M.det_ne_zero
    simp only [FieldData.sub, eA, eM, eN, eZ, eO] at h1 h2 h3
    grind
  · intro v
    obtain ⟨x, y⟩ := v
    rcases F.eq_or_ne x F.zero with hx | hx
    · subst hx
      rcases F.eq_or_ne y F.zero with hy | hy
      · right; subst hy; exact Nonempty.intro ((Stack_A2_GL2 F (gl2 F)).id _)
      · left
        have hi := F.mul_inv y hy
        refine Nonempty.intro (ActionHom.mk (A := A2_GL2_Action F (gl2 F))
          ⟨F.zero, F.inv y, F.neg y, F.zero, ?_⟩ ?_)
        · simp only [FieldData.sub, eA, eM, eN, eZ, eO] at hi ⊢
          grind
        · show (F.add (F.mul F.zero F.zero) (F.mul (F.inv y) y),
            F.add (F.mul (F.neg y) F.zero) (F.mul F.zero y)) = (F.one, F.zero)
          refine pair_eq ?_ ?_ <;> simp only [eA, eM, eN, eZ, eO] at hi ⊢ <;> grind
    · left
      have hi := F.mul_inv x hx
      refine Nonempty.intro (ActionHom.mk (A := A2_GL2_Action F (gl2 F))
        ⟨F.inv x, F.zero, F.neg y, x, ?_⟩ ?_)
      · simp only [FieldData.sub, eA, eM, eN, eZ, eO] at hi ⊢
        grind
      · show (F.add (F.mul (F.inv x) x) (F.mul F.zero y),
          F.add (F.mul (F.neg y) x) (F.mul x y)) = (F.one, F.zero)
        refine pair_eq ?_ ?_ <;> simp only [eA, eM, eN, eZ, eO] at hi ⊢ <;> grind

theorem a2_nT {K : Type} (F : FieldData K) :
    ¬ HasTrivialAut (Stack_A2_GL2 F (gl2 F)) (F.one, F.zero) := by
  unfold HasTrivialAut
  intro hT
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  have h10 : (1 : K) ≠ 0 := F.one_ne_zero
  have hd : F.sub (F.mul F.one F.one) (F.mul F.one F.zero) ≠ F.zero := by
    simp only [FieldData.sub, mul_one', mul_zero', zero_mul', add_zero', F.zero_add,
      F.one_mul, neg_zero']
    exact F.one_ne_zero
  have hact : (A2_GL2_Action F (gl2 F)).act ⟨F.one, F.one, F.zero, F.one, hd⟩ (F.one, F.zero)
      = (F.one, F.zero) := by
    show (F.add (F.mul F.one F.one) (F.mul F.one F.zero),
      F.add (F.mul F.zero F.one) (F.mul F.one F.zero)) = (F.one, F.zero)
    simp only [mul_one', mul_zero', zero_mul', add_zero', F.zero_add, F.one_mul, neg_zero']
  have h := hT (ActionHom.mk _ hact)
  have h2 := congrArg
    (fun f : ActionHom (A2_GL2_Action F (gl2 F)) (F.one, F.zero) (F.one, F.zero) => f.g.b) h
  change F.one = F.zero at h2
  exact F.one_ne_zero h2

theorem a2_nA {K : Type} (F : FieldData K) :
    ¬ HasAbelianAut (Stack_A2_GL2 F (gl2 F)) (F.zero, F.zero) := by
  unfold HasAbelianAut
  intro hA
  letI := gr F
  have eA : ∀ x y : K, F.add x y = x + y := fun _ _ => rfl
  have eM : ∀ x y : K, F.mul x y = x * y := fun _ _ => rfl
  have eN : ∀ x : K, F.neg x = -x := fun _ => rfl
  have eZ : F.zero = 0 := rfl
  have eO : F.one = 1 := rfl
  have h10 : (1 : K) ≠ 0 := F.one_ne_zero
  have hd1 : F.sub (F.mul F.one F.one) (F.mul F.one F.zero) ≠ F.zero := by
    simp only [FieldData.sub, mul_one', mul_zero', zero_mul', add_zero', F.zero_add,
      F.one_mul, neg_zero']
    exact F.one_ne_zero
  have hd2 : F.sub (F.mul F.one F.one) (F.mul F.zero F.one) ≠ F.zero := by
    simp only [FieldData.sub, mul_one', mul_zero', zero_mul', add_zero', F.zero_add,
      F.one_mul, neg_zero']
    exact F.one_ne_zero
  have fix : ∀ M : GL2Elem F, (A2_GL2_Action F (gl2 F)).act M (F.zero, F.zero)
      = (F.zero, F.zero) := by
    intro M
    show (F.add (F.mul M.a F.zero) (F.mul M.b F.zero),
      F.add (F.mul M.c F.zero) (F.mul M.d F.zero)) = (F.zero, F.zero)
    refine pair_eq ?_ ?_ <;> simp only [eA, eM, eN, eZ, eO] <;> grind
  have h := hA (ActionHom.mk ⟨F.one, F.one, F.zero, F.one, hd1⟩ (fix _))
    (ActionHom.mk ⟨F.one, F.zero, F.one, F.one, hd2⟩ (fix _))
  have h2 := congrArg
    (fun f : ActionHom (A2_GL2_Action F (gl2 F)) (F.zero, F.zero) (F.zero, F.zero) => f.g.a) h
  change F.add (F.mul F.one F.one) (F.mul F.zero F.zero)
    = F.add (F.mul F.one F.one) (F.mul F.one F.one) at h2
  simp only [mul_one', mul_zero', add_zero'] at h2
  have h3 := congrArg (fun t => F.add t (F.neg F.one)) h2
  simp only [F.add_assoc, F.add_neg, add_zero'] at h3
  exact F.one_ne_zero h3.symm

theorem ge_two {K : Type} (F : FieldData K) : HasExactlyTwoObjs (Stack_Gerbe_A1_Gm_Z2 F) := by
  unfold HasExactlyTwoObjs ObjIso
  refine ⟨F.one, F.zero, ?_, ?_⟩
  · intro h
    obtain ⟨f⟩ := h
    obtain ⟨u, hu⟩ := f
    change F.mul u.1.val F.one = F.zero at hu
    rw [mul_one'] at hu
    exact u.1.ne_zero hu
  · intro x
    rcases F.eq_or_ne x F.zero with hx | hx
    · right; subst hx; exact Nonempty.intro ((Stack_Gerbe_A1_Gm_Z2 F).id F.zero)
    · left
      exact Nonempty.intro (ActionHom.mk (A := Gerbe_A1_Action F)
        ((GmGroup F).inv ⟨x, hx⟩, false) (by
        show F.mul (F.inv x) x = F.one
        rw [F.mul_comm]; exact F.mul_inv x hx))

theorem ge_nT {K : Type} (F : FieldData K) (y : K) :
    ¬ HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) y := by
  unfold HasTrivialAut
  intro hT
  have h := hT (ActionHom.mk (A := Gerbe_A1_Action F) ((GmGroup F).e, true) (F.one_mul y))
  have h2 := congrArg (fun f : ActionHom (Gerbe_A1_Action F) y y => f.g.2) h
  change true = false at h2
  cases h2

theorem ge_A {K : Type} (F : FieldData K) (x : K) : HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) x := by
  unfold HasAbelianAut
  intro f g
  obtain ⟨⟨u, b⟩, hp⟩ := f
  obtain ⟨⟨v, c⟩, hq⟩ := g
  apply ah_eq
  apply pair_eq
  · apply gm_eq; exact F.mul_comm _ _
  · cases b <;> cases c <;> rfl

theorem mainProof : type_of% @OMA.S_mo_231330.main := by
  refine ⟨⟨T3, ⟨t3F⟩⟩, fun C1 C2 E => part1 C1 C2 E, fun grp => bg1 grp,
    fun g1 g2 => bg2 g1 g2, fun F => ?_⟩
  exact ⟨gl2 F, a1_two F, p1_two F, a2_two F, ge_two F, ⟨a1_T F, a1_A F _, a1_O F⟩,
    ⟨p1_T F, p1_A F _, p1_noO F _⟩, ⟨a2_nT F, a2_nA F⟩, ⟨ge_nT F _, ge_A F _, ge_A F _⟩,
    fun x f => ⟨fun h => congrArg (fun k : ActionHom (A1_Gm_Action F) x x => k.g) h,
      fun h => ah_eq _ _ h⟩,
    ne_O _ _ ⟨_, a1_O F⟩ (p1_noO F),
    ne_Arev _ _ (a1_A F) ⟨_, a2_nA F⟩,
    ne_T _ _ ⟨_, a1_T F⟩ (ge_nT F),
    ne_Arev _ _ (p1_A F) ⟨_, a2_nA F⟩,
    ne_T _ _ ⟨_, p1_T F⟩ (ge_nT F),
    ne_A _ _ ⟨_, a2_nA F⟩ (ge_A F)⟩

end OMA.H231330

theorem OMA.solution : type_of% @OMA.S_mo_231330.main := OMA.H231330.mainProof
