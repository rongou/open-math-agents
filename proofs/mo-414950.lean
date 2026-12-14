import OMAStatements.S_mo_414950
import Mathlib
-- Credit: @pankajarm

namespace OMA.X188w6C

open OMA.S_mo_414950

instance kCR (k : FieldData) : CommRing k.Carrier :=
  letI : Add k.Carrier := ⟨k.add⟩
  letI : Mul k.Carrier := ⟨k.mul⟩
  letI : Neg k.Carrier := ⟨k.neg⟩
  letI : Zero k.Carrier := ⟨k.zero⟩
  letI : One k.Carrier := ⟨k.one⟩
  CommRing.ofMinimalAxioms k.add_assoc k.zero_add k.add_left_neg k.mul_assoc k.mul_comm
    k.one_mul k.left_distrib

instance aRing {k : FieldData} (A : KAlg k) : Ring A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Mul A.Carrier := ⟨A.mul⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : One A.Carrier := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc A.one_mul A.mul_one
    A.left_distrib A.right_distrib

instance aSMul {k : FieldData} (A : KAlg k) : SMul k.Carrier A.Carrier := ⟨A.smul⟩

instance aModule {k : FieldData} (A : KAlg k) : Module k.Carrier A.Carrier :=
  Module.ofMinimalAxioms A.smul_add A.add_smul A.smul_mul A.smul_one

instance aAlgebra {k : FieldData} (A : KAlg k) : Algebra k.Carrier A.Carrier :=
  Algebra.ofModule A.mul_smul_left A.mul_smul_right

section homs
variable {k : FieldData} {A B : KAlg k}

lemma kh_zero (f : KAlgHom A B) : f.toFun 0 = 0 := f.map_zero
lemma kh_one (f : KAlgHom A B) : f.toFun 1 = 1 := f.map_one
lemma kh_add (f : KAlgHom A B) (x y : A.Carrier) : f.toFun (x + y) = f.toFun x + f.toFun y :=
  f.map_add x y
lemma kh_mul (f : KAlgHom A B) (x y : A.Carrier) : f.toFun (x * y) = f.toFun x * f.toFun y :=
  f.map_mul x y
lemma kh_smul (f : KAlgHom A B) (c : k.Carrier) (x : A.Carrier) :
    f.toFun (c • x) = c • f.toFun x := f.map_smul c x
lemma kh_neg (f : KAlgHom A B) (x : A.Carrier) : f.toFun (-x) = -f.toFun x := by
  have h := kh_add f (-x) x
  rw [neg_add_cancel, kh_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm
lemma kh_sub (f : KAlgHom A B) (x y : A.Carrier) : f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, kh_add, kh_neg, ← sub_eq_add_neg]

lemma kh_ext {f g : KAlgHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f, _, _, _, _, _⟩ := f
  obtain ⟨g, _, _, _, _, _⟩ := g
  have : f = g := funext h
  subst this
  rfl

end homs

/-- Two-sided ideals of a `KAlg`. -/
structure KIdeal {k : FieldData} (A : KAlg k) where
  P : A.Carrier → Prop
  zero : P 0
  add : ∀ x y, P x → P y → P (x + y)
  neg : ∀ x, P x → P (-x)
  smul : ∀ (c : k.Carrier) x, P x → P (c • x)
  mulL : ∀ a x, P x → P (a * x)
  mulR : ∀ a x, P x → P (x * a)

section quot
variable {k : FieldData} {A : KAlg k}

def kSetoid (I : KIdeal A) : Setoid A.Carrier where
  r x y := I.P (x - y)
  iseqv := ⟨fun x => by simpa using I.zero,
    fun {x y} h => by have := I.neg _ h; simpa [neg_sub] using this,
    fun {x y z} h1 h2 => by have := I.add _ _ h1 h2; simpa [sub_add_sub_cancel] using this⟩

def quotK (I : KIdeal A) : KAlg k where
  Carrier := Quotient (kSetoid I)
  zero := Quotient.mk _ 0
  one := Quotient.mk _ 1
  add := Quotient.map₂ (· + ·) (fun a b h c d h' => by
    change I.P (a + c - (b + d))
    have := I.add _ _ h h'
    convert this using 1; abel)
  neg := Quotient.map (fun a => -a) (fun a b h => by
    change I.P (-a - -b)
    have := I.neg _ h
    convert this using 1; abel)
  mul := Quotient.map₂ (· * ·) (fun a b h c d h' => by
    change I.P (a * c - b * d)
    have := I.add _ _ (I.mulR c _ h) (I.mulL b _ h')
    convert this using 1; noncomm_ring)
  smul c := Quotient.map (fun a => c • a) (fun a b h => by
    change I.P (c • a - c • b)
    rw [← smul_sub]
    exact I.smul c _ h)
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Quot.mk _) (add_assoc a b c)
  zero_add := by
    rintro ⟨a⟩; exact congrArg (Quot.mk _) (zero_add a)
  add_left_neg := by
    rintro ⟨a⟩; exact congrArg (Quot.mk _) (neg_add_cancel a)
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩; exact congrArg (Quot.mk _) (add_comm a b)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Quot.mk _) (mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩; exact congrArg (Quot.mk _) (one_mul a)
  mul_one := by
    rintro ⟨a⟩; exact congrArg (Quot.mk _) (mul_one a)
  left_distrib := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Quot.mk _) (mul_add a b c)
  right_distrib := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg (Quot.mk _) (add_mul a b c)
  smul_one := by
    rintro ⟨a⟩; exact congrArg (Quot.mk _) (one_smul k.Carrier a)
  smul_mul := by
    intro c d; rintro ⟨a⟩; exact congrArg (Quot.mk _) (mul_smul c d a)
  smul_add := by
    intro c; rintro ⟨a⟩ ⟨b⟩; exact congrArg (Quot.mk _) (smul_add c a b)
  add_smul := by
    intro c d; rintro ⟨a⟩; exact congrArg (Quot.mk _) (add_smul c d a)
  mul_smul_left := by
    intro c; rintro ⟨a⟩ ⟨b⟩; exact congrArg (Quot.mk _) (smul_mul_assoc c a b)
  mul_smul_right := by
    intro c; rintro ⟨a⟩ ⟨b⟩; exact congrArg (Quot.mk _) (mul_smul_comm c a b)

def qHom (I : KIdeal A) : KAlgHom A (quotK I) where
  toFun := Quotient.mk _
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

def qLift {B : KAlg k} (I : KIdeal A) (f : KAlgHom A B) (hf : ∀ x, I.P x → f.toFun x = 0) :
    KAlgHom (quotK I) B where
  toFun := Quotient.lift f.toFun (fun a b h => by
    have := hf _ h
    rw [kh_sub] at this
    exact sub_eq_zero.mp this)
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := by rintro ⟨a⟩ ⟨b⟩; exact f.map_add a b
  map_mul := by rintro ⟨a⟩ ⟨b⟩; exact f.map_mul a b
  map_smul := by intro c; rintro ⟨a⟩; exact f.map_smul c a

lemma quot_ext {B : KAlg k} (I : KIdeal A) {f g : KAlgHom (quotK I) B}
    (h : ∀ x, f.toFun ((qHom I).toFun x) = g.toFun ((qHom I).toFun x)) : f = g := by
  apply kh_ext
  rintro ⟨x⟩
  exact h x

lemma q_surj (I : KIdeal A) (y : (quotK I).Carrier) : ∃ x, (qHom I).toFun x = y := by
  rcases y with ⟨x⟩
  exact ⟨x, rfl⟩

lemma q_zero_iff (I : KIdeal A) (x : A.Carrier) :
    (qHom I).toFun x = (quotK I).zero ↔ I.P x := by
  change Quotient.mk _ x = Quotient.mk _ 0 ↔ _
  rw [Quotient.eq]
  change I.P (x - 0) ↔ _
  rw [sub_zero]

end quot

section dg
variable {k : FieldData}

def dg0 (R : DGAlgLe0 k) : KAlg k where
  Carrier := R.Carrier 0
  zero := R.zero 0
  one := R.one
  add := R.add 0
  neg := R.neg 0
  mul := R.mul 0 0
  smul := R.smul 0
  add_assoc := R.add_assoc 0
  zero_add := R.zero_add 0
  add_left_neg := R.add_left_neg 0
  add_comm := R.add_comm 0
  mul_assoc a b c := (cast_eq _ _).symm.trans (R.mul_assoc 0 0 0 a b c)
  one_mul a := (cast_eq _ _).symm.trans (R.one_mul 0 a)
  mul_one := R.mul_one 0
  left_distrib := R.left_distrib 0 0
  right_distrib := R.right_distrib 0 0
  smul_one := R.smul_one 0
  smul_mul := R.smul_mul 0
  smul_add := R.smul_add 0
  add_smul := R.add_smul 0
  mul_smul_left := R.mul_smul_left 0 0
  mul_smul_right := R.mul_smul_right 0 0

def bIdeal (R : DGAlgLe0 k) : KIdeal (dg0 R) where
  P x := ∃ y : R.Carrier 1, R.d 0 y = x
  zero := ⟨R.zero 1, R.d_zero 0⟩
  add := by
    rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨R.add 1 y y', R.d_add 0 y y'⟩
  neg := by
    rintro _ ⟨y, rfl⟩
    refine ⟨R.neg 1 y, ?_⟩
    have h : R.d 0 (R.add 1 (R.neg 1 y) y) = R.add 0 (R.d 0 (R.neg 1 y)) (R.d 0 y) :=
      R.d_add 0 _ _
    have hz : R.d 0 (R.zero 1) = R.zero 0 := R.d_zero 0
    rw [R.add_left_neg, hz] at h
    exact @eq_neg_of_add_eq_zero_left (dg0 R).Carrier _ _ _ h.symm
  smul := by
    rintro c _ ⟨y, rfl⟩
    exact ⟨R.smul 1 c y, R.d_smul 0 c y⟩
  mulL := by
    rintro a _ ⟨y, rfl⟩
    exact ⟨_, (R.leibniz_left0 0 a y).trans (cast_eq _ _)⟩
  mulR := by
    rintro a _ ⟨y, rfl⟩
    exact ⟨_, R.leibniz_right0 0 y a⟩

def H0 (R : DGAlgLe0 k) : KAlg k := quotK (bIdeal R)

def unitH (R : DGAlgLe0 k) : DGAlgLe0Hom R (iotaAlg k (H0 R)) where
  map
    | 0, x => (qHom (bIdeal R)).toFun x
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => rfl
    | _ + 1 => rfl
  map_add
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_smul
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_d
    | 0, y => (q_zero_iff (bIdeal R) (R.d 0 y)).mpr ⟨y, rfl⟩
    | _ + 1, _ => rfl
  map_one := rfl
  map_mul
    | 0, 0, _, _ => rfl
    | 0, _ + 1, _, _ => rfl
    | _ + 1, 0, _, _ => rfl
    | _ + 1, _ + 1, _, _ => rfl

lemma dgh_ext {R S : DGAlgLe0 k} {f g : DGAlgLe0Hom R S} (h : ∀ n x, f.map n x = g.map n x) :
    f = g := by
  obtain ⟨⟨fm, _, _, _, _⟩, _, _⟩ := f
  obtain ⟨⟨gm, _, _, _, _⟩, _, _⟩ := g
  have : fm = gm := funext fun n => funext (h n)
  subst this
  rfl

def toKH {R : DGAlgLe0 k} {A : KAlg k} (φ : DGAlgLe0Hom R (iotaAlg k A)) : KAlgHom (dg0 R) A where
  toFun := φ.map 0
  map_zero := φ.map_zero 0
  map_one := φ.map_one
  map_add := φ.map_add 0
  map_mul := φ.map_mul 0 0
  map_smul := φ.map_smul 0

lemma toKH_kill {R : DGAlgLe0 k} {A : KAlg k} (φ : DGAlgLe0Hom R (iotaAlg k A)) :
    ∀ x, (bIdeal R).P x → (toKH φ).toFun x = 0 := by
  rintro _ ⟨y, rfl⟩
  exact φ.map_d 0 y

def homOfDG {A B : KAlg k} (φ : DGAlgLe0Hom (iotaAlg k A) (iotaAlg k B)) : KAlgHom A B where
  toFun := φ.map 0
  map_zero := φ.map_zero 0
  map_one := φ.map_one
  map_add := φ.map_add 0
  map_mul := φ.map_mul 0 0
  map_smul := φ.map_smul 0

def jHom (A : KAlg k) : KAlgHom (dg0 (iotaAlg k A)) A where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

def jHom' (A : KAlg k) : KAlgHom A (dg0 (iotaAlg k A)) where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

theorem part1a (A B : KAlg k) :
      (∀ f g : KAlgHom A B, iotaHom f = iotaHom g → f = g) ∧
      (∀ φ : DGAlgLe0Hom (iotaAlg k A) (iotaAlg k B), ∃ f : KAlgHom A B, iotaHom f = φ) := by
  constructor
  · intro f g h
    apply kh_ext
    intro x
    have := congrArg (fun φ : DGAlgLe0Hom (iotaAlg k A) (iotaAlg k B) => φ.map 0 x) h
    exact this
  · intro φ
    refine ⟨homOfDG φ, ?_⟩
    apply dgh_ext
    intro n x
    rcases n with _ | n
    · rfl
    · rfl

theorem part1b :
    ∃ (H0 : DGAlgLe0 k → KAlg k)
       (unit : ∀ R, DGAlgLe0Hom R (iotaAlg k (H0 R))),
      (∀ (R : DGAlgLe0 k) (A : KAlg k) (φ : DGAlgLe0Hom R (iotaAlg k A)),
        ∃! ψ : KAlgHom (H0 R) A,
          ∀ n x, (iotaHom ψ).map n ((unit R).map n x) = φ.map n x) ∧
      (∀ A : KAlg k, Nonempty (KAlgIso (H0 (iotaAlg k A)) A)) := by
  refine ⟨H0, unitH, ?_, ?_⟩
  · intro R A φ
    refine ⟨qLift (bIdeal R) (toKH φ) (toKH_kill φ), ?_, ?_⟩
    · intro n x
      rcases n with _ | n
      · rfl
      · rfl
    · intro ψ hψ
      apply quot_ext
      intro x
      exact hψ 0 x
  · intro A
    let I := bIdeal (iotaAlg k A)
    let j := jHom A
    let j' := jHom' A
    have hj : ∀ x, I.P x → j.toFun x = 0 := by
      rintro _ ⟨y, rfl⟩
      rfl
    exact ⟨⟨qLift I j hj, (qHom I).comp j', by rintro ⟨x⟩; rfl, fun _ => rfl⟩⟩

def prodK (A B : KAlg k) : KAlg k where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  one := (A.one, B.one)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  mul x y := (A.mul x.1 y.1, B.mul x.2 y.2)
  smul c x := (A.smul c x.1, B.smul c x.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_left_neg _ := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  mul_assoc _ _ _ := Prod.ext (A.mul_assoc _ _ _) (B.mul_assoc _ _ _)
  one_mul _ := Prod.ext (A.one_mul _) (B.one_mul _)
  mul_one _ := Prod.ext (A.mul_one _) (B.mul_one _)
  left_distrib _ _ _ := Prod.ext (A.left_distrib _ _ _) (B.left_distrib _ _ _)
  right_distrib _ _ _ := Prod.ext (A.right_distrib _ _ _) (B.right_distrib _ _ _)
  smul_one _ := Prod.ext (A.smul_one _) (B.smul_one _)
  smul_mul _ _ _ := Prod.ext (A.smul_mul _ _ _) (B.smul_mul _ _ _)
  smul_add _ _ _ := Prod.ext (A.smul_add _ _ _) (B.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (A.add_smul _ _ _) (B.add_smul _ _ _)
  mul_smul_left _ _ _ := Prod.ext (A.mul_smul_left _ _ _) (B.mul_smul_left _ _ _)
  mul_smul_right _ _ _ := Prod.ext (A.mul_smul_right _ _ _) (B.mul_smul_right _ _ _)

def pr1 (A B : KAlg k) : KAlgHom (prodK A B) A where
  toFun x := x.1
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

def pr2 (A B : KAlg k) : KAlgHom (prodK A B) B where
  toFun x := x.2
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

def pairH {R : DGAlgLe0 k} {A B : KAlg k} (f : DGAlgLe0Hom R (iotaAlg k A))
    (g : DGAlgLe0Hom R (iotaAlg k B)) : DGAlgLe0Hom R (iotaAlg k (prodK A B)) where
  map
    | 0, x => (f.map 0 x, g.map 0 x)
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => Prod.ext (f.map_zero 0) (g.map_zero 0)
    | _ + 1 => rfl
  map_add
    | 0, x, y => Prod.ext (f.map_add 0 x y) (g.map_add 0 x y)
    | _ + 1, _, _ => rfl
  map_smul
    | 0, c, x => Prod.ext (f.map_smul 0 c x) (g.map_smul 0 c x)
    | _ + 1, _, _ => rfl
  map_d
    | 0, y => Prod.ext (f.map_d 0 y) (g.map_d 0 y)
    | _ + 1, _ => rfl
  map_one := Prod.ext f.map_one g.map_one
  map_mul
    | 0, 0, a, b => Prod.ext (f.map_mul 0 0 a b) (g.map_mul 0 0 a b)
    | 0, _ + 1, _, _ => rfl
    | _ + 1, 0, _, _ => rfl
    | _ + 1, _ + 1, _, _ => rfl

theorem part1c (A B : KAlg k) : ∃ (P : KAlg k) (p₁ : KAlgHom P A) (p₂ : KAlgHom P B),
      ∀ (R : DGAlgLe0 k) (f : DGAlgLe0Hom R (iotaAlg k A)) (g : DGAlgLe0Hom R (iotaAlg k B)),
        ∃! h : DGAlgLe0Hom R (iotaAlg k P),
          (∀ n x, (iotaHom p₁).map n (h.map n x) = f.map n x) ∧
          (∀ n x, (iotaHom p₂).map n (h.map n x) = g.map n x) := by
  refine ⟨prodK A B, pr1 A B, pr2 A B, fun R f g => ⟨pairH f g, ⟨?_, ?_⟩, ?_⟩⟩
  · intro n x; rcases n with _ | n <;> rfl
  · intro n x; rcases n with _ | n <;> rfl
  · rintro h ⟨h1, h2⟩
    apply dgh_ext
    intro n x
    rcases n with _ | n
    · exact Prod.ext (h1 0 x) (h2 0 x)
    · rfl

def eqK {A B : KAlg k} (u v : KAlgHom A B) : KAlg k where
  Carrier := {a : A.Carrier // u.toFun a = v.toFun a}
  zero := ⟨0, by rw [kh_zero, kh_zero]⟩
  one := ⟨1, by rw [kh_one, kh_one]⟩
  add x y := ⟨x.1 + y.1, by rw [kh_add, kh_add, x.2, y.2]⟩
  neg x := ⟨-x.1, by rw [kh_neg, kh_neg, x.2]⟩
  mul x y := ⟨x.1 * y.1, by rw [kh_mul, kh_mul, x.2, y.2]⟩
  smul c x := ⟨c • x.1, by rw [kh_smul, kh_smul, x.2]⟩
  add_assoc _ _ _ := Subtype.ext (A.add_assoc _ _ _)
  zero_add _ := Subtype.ext (A.zero_add _)
  add_left_neg _ := Subtype.ext (A.add_left_neg _)
  add_comm _ _ := Subtype.ext (A.add_comm _ _)
  mul_assoc _ _ _ := Subtype.ext (A.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (A.one_mul _)
  mul_one _ := Subtype.ext (A.mul_one _)
  left_distrib _ _ _ := Subtype.ext (A.left_distrib _ _ _)
  right_distrib _ _ _ := Subtype.ext (A.right_distrib _ _ _)
  smul_one _ := Subtype.ext (A.smul_one _)
  smul_mul _ _ _ := Subtype.ext (A.smul_mul _ _ _)
  smul_add _ _ _ := Subtype.ext (A.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (A.add_smul _ _ _)
  mul_smul_left _ _ _ := Subtype.ext (A.mul_smul_left _ _ _)
  mul_smul_right _ _ _ := Subtype.ext (A.mul_smul_right _ _ _)

def eqIncl {A B : KAlg k} (u v : KAlgHom A B) : KAlgHom (eqK u v) A where
  toFun x := x.1
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

def eqLiftH {R : DGAlgLe0 k} {A B : KAlg k} (u v : KAlgHom A B) (h : DGAlgLe0Hom R (iotaAlg k A))
    (hh : ∀ x, u.toFun (h.map 0 x) = v.toFun (h.map 0 x)) :
    DGAlgLe0Hom R (iotaAlg k (eqK u v)) where
  map
    | 0, x => ⟨h.map 0 x, hh x⟩
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => Subtype.ext (h.map_zero 0)
    | _ + 1 => rfl
  map_add
    | 0, x, y => Subtype.ext (h.map_add 0 x y)
    | _ + 1, _, _ => rfl
  map_smul
    | 0, c, x => Subtype.ext (h.map_smul 0 c x)
    | _ + 1, _, _ => rfl
  map_d
    | 0, y => Subtype.ext (h.map_d 0 y)
    | _ + 1, _ => rfl
  map_one := Subtype.ext h.map_one
  map_mul
    | 0, 0, a, b => Subtype.ext (h.map_mul 0 0 a b)
    | 0, _ + 1, _, _ => rfl
    | _ + 1, 0, _, _ => rfl
    | _ + 1, _ + 1, _, _ => rfl

theorem part1d (A B : KAlg k) (u v : KAlgHom A B) : ∃ (E : KAlg k) (e : KAlgHom E A),
      (∀ x, u.toFun (e.toFun x) = v.toFun (e.toFun x)) ∧
      (∀ (R : DGAlgLe0 k) (h : DGAlgLe0Hom R (iotaAlg k A)),
        (∀ n x, (iotaHom u).map n (h.map n x) = (iotaHom v).map n (h.map n x)) →
        ∃! t : DGAlgLe0Hom R (iotaAlg k E),
          ∀ n x, (iotaHom e).map n (t.map n x) = h.map n x) := by
  refine ⟨eqK u v, eqIncl u v, fun x => x.2, fun R h hh => ⟨eqLiftH u v h (hh 0), ?_, ?_⟩⟩
  · intro n x; rcases n with _ | n <;> rfl
  · intro t ht
    apply dgh_ext
    intro n x
    rcases n with _ | n
    · exact Subtype.ext (ht 0 x)
    · rfl

def R0 (k : FieldData) : DGAlgLe0 k where
  Carrier _ := k.Carrier
  zero _ := 0
  add _ a b := a + b
  neg _ a := -a
  smul _ c a := c * a
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_left_neg _ := neg_add_cancel
  add_comm _ := add_comm
  smul_one _ := one_mul
  smul_mul _ := mul_assoc
  smul_add _ := mul_add
  add_smul _ := add_mul
  d _ _ := 0
  d_zero _ := rfl
  d_add _ _ _ := (add_zero 0).symm
  d_smul _ c _ := (mul_zero c).symm
  d_comp _ _ := rfl
  one := 1
  mul _ _ a b := a * b
  mul_assoc _ _ _ a b c := (cast_eq _ _).trans (mul_assoc a b c)
  one_mul _ a := (cast_eq _ _).trans (one_mul a)
  mul_one _ a := mul_one a
  left_distrib _ _ := mul_add
  right_distrib _ _ := add_mul
  mul_smul_left _ _ c a b := mul_assoc c a b
  mul_smul_right _ _ c a b := mul_left_comm a c b
  leibniz_right0 _ _ b := (zero_mul b).symm
  leibniz_left0 _ a _ := by simp
  leibniz_pos p q a b := by simp [ChLe0.signPow]

theorem part2a : ∃ R : DGAlgLe0 k,
      HasNonzeroNegCohom R.toChLe0 0 ∧
      (∀ (A : KAlg k) (f : DGAlgLe0Hom R (iotaAlg k A)), ¬ IsQuasiIso f.toChLe0Hom) ∧
      (∀ (A : KAlg k) (f : DGAlgLe0Hom (iotaAlg k A) R), ¬ IsQuasiIso f.toChLe0Hom) := by
  refine ⟨R0 k, ⟨(1 : k.Carrier), rfl, ?_⟩, ?_, ?_⟩
  · rintro ⟨y, hy⟩; exact k.zero_ne_one hy
  · intro A f hq
    obtain ⟨y, hy⟩ := hq.2.2.2 0 (1 : k.Carrier) rfl ⟨PUnit.unit, rfl⟩
    exact k.zero_ne_one hy
  · intro A f hq
    obtain ⟨x, _, y, hy⟩ := hq.2.2.1 0 (1 : k.Carrier) rfl
    have hx : f.map 1 x = (R0 k).zero 1 := f.map_zero 1
    have hy' : (R0 k).d 1 y = (R0 k).add 1 ((R0 k).zero 1) ((R0 k).neg 1 (1 : k.Carrier)) := by
      rw [← hx]; exact hy
    have h2 : (0 : k.Carrier) = 0 + -1 := hy'
    rw [zero_add] at h2
    apply k.zero_ne_one
    have : (1 : k.Carrier) = 0 := neg_eq_zero.mp h2.symm
    exact this.symm

theorem part2b (R : KAlg k) :
      ¬ Nonempty (AlgPShIso (algPShCoprod (yonedaAlg k (baseKAlg k)) (yonedaAlg k (baseKAlg k)))
        (yonedaAlg k R)) := by
  rintro ⟨φ⟩
  have sub : ∀ f g : KAlgHom (baseKAlg k) R, f = g := by
    intro f g; apply kh_ext; intro c
    have hc : c = (baseKAlg k).smul c (baseKAlg k).one := (mul_one c).symm
    calc f.toFun c = f.toFun ((baseKAlg k).smul c (baseKAlg k).one) := congrArg _ hc
      _ = R.smul c R.one := by
        have := f.map_smul c (baseKAlg k).one; rw [f.map_one] at this; exact this
      _ = g.toFun ((baseKAlg k).smul c (baseKAlg k).one) := by
        have := g.map_smul c (baseKAlg k).one; rw [g.map_one] at this; exact this.symm
      _ = g.toFun c := congrArg _ hc.symm
  have h := φ.left_inv (baseKAlg k) (Sum.inl (KAlgHom.id _))
  have e := sub (φ.toFun (baseKAlg k) (Sum.inl (KAlgHom.id _)))
    (φ.toFun (baseKAlg k) (Sum.inr (KAlgHom.id _)))
  have h2 := φ.left_inv (baseKAlg k) (Sum.inr (KAlgHom.id _))
  have h3 := h.symm.trans ((congrArg (φ.invFun (baseKAlg k)) e).trans h2)
  cases h3

theorem part2c (A B : KAlg k) (hB : B.zero ≠ B.one) :
      (¬ ∃ f : KAlgHom A B, ∀ a, f.toFun a = B.zero) ∧
      (∀ f g : KAlgHom A B, ¬ ∃ h : KAlgHom A B, ∀ a, h.toFun a = B.add (f.toFun a) (g.toFun a)) := by
  constructor
  · rintro ⟨f, hf⟩; exact hB ((hf A.one).symm.trans f.map_one)
  · rintro f g ⟨h, hh⟩
    have e := hh A.one
    rw [h.map_one, f.map_one, g.map_one] at e
    have e' : (1 : B.Carrier) = 1 + 1 := e
    apply hB
    show (0 : B.Carrier) = 1
    calc (0 : B.Carrier) = 1 - 1 := (sub_self 1).symm
      _ = (1 + 1) - 1 := by rw [← e']
      _ = 1 := add_sub_cancel_right 1 1

end dg

section free
variable {k : FieldData}

def freeA (k : FieldData) (n : ℕ) : KAlg k where
  Carrier := FreeAlgebra k.Carrier (Fin n)
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  smul c x := c • x
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_one := one_smul _
  smul_mul := mul_smul
  smul_add := smul_add
  add_smul := add_smul
  mul_smul_left := smul_mul_assoc
  mul_smul_right := mul_smul_comm

def freeLift {n : ℕ} (A : KAlg k) (v : Fin n → A.Carrier) : KAlgHom (freeA k n) A where
  toFun := FreeAlgebra.lift k.Carrier v
  map_zero := map_zero _
  map_one := map_one _
  map_add := map_add _
  map_mul := map_mul _
  map_smul := map_smul _

def toAH {n : ℕ} {A : KAlg k} (f : KAlgHom (freeA k n) A) :
    FreeAlgebra k.Carrier (Fin n) →ₐ[k.Carrier] A.Carrier where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := f.map_zero
  map_add' := f.map_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h1 := f.map_smul r (freeA k n).one
    rw [f.map_one] at h1
    exact h1

lemma freeUnique {n : ℕ} {A : KAlg k} (f g : KAlgHom (freeA k n) A)
    (h : ∀ i : Fin n, f.toFun (FreeAlgebra.ι k.Carrier i) = g.toFun (FreeAlgebra.ι k.Carrier i)) :
    f = g := by
  have : toAH f = toAH g := FreeAlgebra.hom_ext (funext h)
  exact kh_ext (fun x => DFunLike.congr_fun this x)

def FS (k : FieldData) : FreeAlgSystem k where
  alg := freeA k
  gen _ i := FreeAlgebra.ι k.Carrier i
  lift A v := freeLift A v
  lift_gen _ v i := FreeAlgebra.lift_ι_apply v i
  lift_unique f g h := freeUnique f g h

end free

section law
variable {k : FieldData} (F : FreeAlgSystem k)

def sub {n : ℕ} (t : (F.alg n).Carrier) : KAlgHom (F.alg 1) (F.alg n) :=
  F.lift (F.alg n) (fun _ => t)

lemma sub_comp {m n : ℕ} (s : Fin n → (F.alg m).Carrier) (t : (F.alg n).Carrier) :
    KAlgHom.comp (F.lift (F.alg m) s) (sub F t) = sub F ((F.lift (F.alg m) s).toFun t) := by
  apply F.lift_unique
  intro i
  show (F.lift (F.alg m) s).toFun ((sub F t).toFun (F.gen 1 i)) = (sub F _).toFun (F.gen 1 i)
  unfold sub
  rw [F.lift_gen, F.lift_gen]

variable (X : ProdPresPSh F)

def op {n : ℕ} (t : (F.alg n).Carrier) (y : X.Obj n) : X.Obj 1 := X.map (sub F t) y

def tup {n : ℕ} (a : Fin n → X.Obj 1) : X.Obj n := (X.equivFin n).symm a

lemma tup_eq {n : ℕ} (a : Fin n → X.Obj 1) (z : X.Obj n)
    (h : ∀ i, X.map (F.coordHom n i) z = a i) : tup F X a = z := by
  unfold tup
  rw [Equiv.symm_apply_eq]
  funext i
  rw [X.equivFin_apply]
  exact (h i).symm

lemma op_gen {n : ℕ} (i : Fin n) (y : X.Obj n) : op F X (F.gen n i) y = X.equivFin n y i :=
  (X.equivFin_apply n y i).symm

lemma var {n : ℕ} (a : Fin n → X.Obj 1) (i : Fin n) : a i = op F X (F.gen n i) (tup F X a) := by
  rw [op_gen]; unfold tup; rw [Equiv.apply_symm_apply]

lemma map_lift {m n : ℕ} (s : Fin n → (F.alg m).Carrier) (y : X.Obj m) :
    X.map (F.lift (F.alg m) s) y = tup F X (fun i => op F X (s i) y) := by
  symm
  apply tup_eq
  intro i
  rw [← X.map_comp]
  show X.map (KAlgHom.comp (F.lift (F.alg m) s) (sub F (F.gen n i))) y = _
  rw [sub_comp, F.lift_gen]
  rfl

lemma compose {m n : ℕ} (s : Fin n → (F.alg m).Carrier) (t : (F.alg n).Carrier) (y : X.Obj m) :
    op F X t (tup F X (fun i => op F X (s i) y)) = op F X ((F.lift (F.alg m) s).toFun t) y := by
  rw [← map_lift]
  unfold op
  rw [← X.map_comp, sub_comp]

def eAdd (a b : X.Obj 1) : X.Obj 1 := op F X (F.gen 2 0 + F.gen 2 1) (tup F X ![a, b])
def eMul (a b : X.Obj 1) : X.Obj 1 := op F X (F.gen 2 0 * F.gen 2 1) (tup F X ![a, b])
def eNeg (a : X.Obj 1) : X.Obj 1 := op F X (-F.gen 1 0) (tup F X ![a])
def eSmul (c : k.Carrier) (a : X.Obj 1) : X.Obj 1 := op F X (c • F.gen 1 0) (tup F X ![a])
def eZero : X.Obj 1 := op F X (0 : (F.alg 0).Carrier) (tup F X ![])
def eOne : X.Obj 1 := op F X (1 : (F.alg 0).Carrier) (tup F X ![])

variable {F X}

lemma vec2 {m : ℕ} (t s : (F.alg m).Carrier) (y : X.Obj m) :
    (![op F X t y, op F X s y] : Fin 2 → X.Obj 1) = fun i => op F X (![t, s] i) y := by
  funext i; fin_cases i <;> rfl

lemma vec1 {m : ℕ} (t : (F.alg m).Carrier) (y : X.Obj m) :
    (![op F X t y] : Fin 1 → X.Obj 1) = fun i => op F X (![t] i) y := by
  funext i; fin_cases i; rfl

lemma vec0 {m : ℕ} (y : X.Obj m) :
    (![] : Fin 0 → X.Obj 1) = fun i => op F X ((![] : Fin 0 → (F.alg m).Carrier) i) y := by
  funext i; exact i.elim0

lemma op_add {m : ℕ} (t s : (F.alg m).Carrier) (y : X.Obj m) :
    eAdd F X (op F X t y) (op F X s y) = op F X (t + s) y := by
  unfold eAdd
  rw [vec2, compose, kh_add, F.lift_gen, F.lift_gen]
  rfl

lemma op_mul {m : ℕ} (t s : (F.alg m).Carrier) (y : X.Obj m) :
    eMul F X (op F X t y) (op F X s y) = op F X (t * s) y := by
  unfold eMul
  rw [vec2, compose, kh_mul, F.lift_gen, F.lift_gen]
  rfl

lemma op_neg {m : ℕ} (t : (F.alg m).Carrier) (y : X.Obj m) :
    eNeg F X (op F X t y) = op F X (-t) y := by
  unfold eNeg
  rw [vec1, compose, kh_neg, F.lift_gen]
  rfl

lemma op_smul {m : ℕ} (c : k.Carrier) (t : (F.alg m).Carrier) (y : X.Obj m) :
    eSmul F X c (op F X t y) = op F X (c • t) y := by
  unfold eSmul
  rw [vec1, compose, kh_smul, F.lift_gen]
  rfl

lemma op_zero {m : ℕ} (y : X.Obj m) : eZero F X = op F X 0 y := by
  unfold eZero
  rw [vec0 y, compose, kh_zero]

lemma op_one {m : ℕ} (y : X.Obj m) : eOne F X = op F X 1 y := by
  unfold eOne
  rw [vec0 y, compose, kh_one]

lemma v3 (a b c : X.Obj 1) : ∃ y : X.Obj 3, a = op F X (F.gen 3 0) y ∧ b = op F X (F.gen 3 1) y ∧
    c = op F X (F.gen 3 2) y :=
  ⟨tup F X ![a, b, c], var F X ![a, b, c] 0, var F X ![a, b, c] 1, var F X ![a, b, c] 2⟩

lemma v2 (a b : X.Obj 1) : ∃ y : X.Obj 2, a = op F X (F.gen 2 0) y ∧ b = op F X (F.gen 2 1) y :=
  ⟨tup F X ![a, b], var F X ![a, b] 0, var F X ![a, b] 1⟩

lemma v1 (a : X.Obj 1) : ∃ y : X.Obj 1, a = op F X (F.gen 1 0) y :=
  ⟨tup F X ![a], var F X ![a] 0⟩

variable (F X)

def EX : KAlg k where
  Carrier := X.Obj 1
  zero := eZero F X
  one := eOne F X
  add := eAdd F X
  neg := eNeg F X
  mul := eMul F X
  smul := eSmul F X
  add_assoc a b c := by
    obtain ⟨y, rfl, rfl, rfl⟩ := v3 a b c
    simp only [op_add]; rw [add_assoc]
  zero_add a := by
    obtain ⟨y, rfl⟩ := v1 a
    rw [op_zero y, op_add, zero_add]
  add_left_neg a := by
    obtain ⟨y, rfl⟩ := v1 a
    rw [op_zero y, op_neg, op_add, neg_add_cancel]
  add_comm a b := by
    obtain ⟨y, rfl, rfl⟩ := v2 a b
    rw [op_add, op_add, add_comm]
  mul_assoc a b c := by
    obtain ⟨y, rfl, rfl, rfl⟩ := v3 a b c
    simp only [op_mul]; rw [mul_assoc]
  one_mul a := by
    obtain ⟨y, rfl⟩ := v1 a
    rw [op_one y, op_mul, one_mul]
  mul_one a := by
    obtain ⟨y, rfl⟩ := v1 a
    rw [op_one y, op_mul, mul_one]
  left_distrib a b c := by
    obtain ⟨y, rfl, rfl, rfl⟩ := v3 a b c
    simp only [op_add, op_mul]; rw [mul_add]
  right_distrib a b c := by
    obtain ⟨y, rfl, rfl, rfl⟩ := v3 a b c
    simp only [op_add, op_mul]; rw [add_mul]
  smul_one a := by
    obtain ⟨y, rfl⟩ := v1 a
    rw [op_smul]
    exact congrArg (fun t => op F X t y) (one_smul k.Carrier _)
  smul_mul c d a := by
    obtain ⟨y, rfl⟩ := v1 a
    rw [op_smul, op_smul, op_smul]
    exact congrArg (fun t => op F X t y) (mul_smul c d _)
  smul_add c a b := by
    obtain ⟨y, rfl, rfl⟩ := v2 a b
    rw [op_add, op_smul, op_smul, op_smul, op_add, smul_add]
  add_smul c d a := by
    obtain ⟨y, rfl⟩ := v1 a
    rw [op_smul, op_smul, op_smul, op_add]
    exact congrArg (fun t => op F X t y) (add_smul c d _)
  mul_smul_left c a b := by
    obtain ⟨y, rfl, rfl⟩ := v2 a b
    rw [op_smul, op_mul, op_mul, op_smul, smul_mul_assoc]
  mul_smul_right c a b := by
    obtain ⟨y, rfl, rfl⟩ := v2 a b
    rw [op_smul, op_mul, op_mul, op_smul, mul_smul_comm]

def evH {n : ℕ} (y : X.Obj n) : KAlgHom (F.alg n) (EX F X) where
  toFun t := op F X t y
  map_zero := (op_zero y).symm
  map_one := (op_one y).symm
  map_add t s := (op_add t s y).symm
  map_mul t s := (op_mul t s y).symm
  map_smul c t := (op_smul c t y).symm

lemma lift_EX {n : ℕ} (a : Fin n → (EX F X).Carrier) : F.lift (EX F X) a = evH F X (tup F X a) := by
  apply F.lift_unique
  intro i
  exact (F.lift_gen (EX F X) a i).trans (var F X a i)

def YA (A : KAlg k) : ProdPresPSh F where
  Obj n := Fin n → A.Carrier
  map {m _} f x := fun i => (F.lift A x).toFun (f.toFun (F.gen m i))
  map_id n x := funext fun i => F.lift_gen A x i
  map_comp {l _ _} g f x := funext fun i => by
    have h : F.lift A (fun j => (F.lift A x).toFun (g.toFun (F.gen _ j))) =
        KAlgHom.comp (F.lift A x) g := by
      apply F.lift_unique
      intro j
      rw [F.lift_gen]
      rfl
    show (F.lift A x).toFun (g.toFun (f.toFun (F.gen l i))) = _
    rw [h]
    rfl
  equivFin n :=
    { toFun := fun x i _ => x i
      invFun := fun a i => a i 0
      left_inv := fun _ => rfl
      right_inv := fun a => funext fun i => funext fun j => by rw [Subsingleton.elim j 0] }
  equivFin_apply n x i := funext fun j => by
    show x i = (F.lift A x).toFun ((F.coordHom n i).toFun (F.gen 1 j))
    unfold FreeAlgSystem.coordHom
    rw [F.lift_gen, F.lift_gen]

lemma opY {A : KAlg k} {n : ℕ} (t : (F.alg n).Carrier) (y : (YA F A).Obj n) (j : Fin 1) :
    op F (YA F A) t y j = (F.lift A y).toFun t := by
  show (F.lift A y).toFun ((sub F t).toFun (F.gen 1 j)) = _
  unfold sub
  rw [F.lift_gen]

lemma tupY {A : KAlg k} {n : ℕ} (a : Fin n → (YA F A).Obj 1) :
    tup F (YA F A) a = fun i => a i 0 := rfl

def isoEYto (A : KAlg k) : KAlgHom (EX F (YA F A)) A where
  toFun a := a 0
  map_zero := by
    show op F (YA F A) _ _ 0 = _
    rw [opY]; exact kh_zero _
  map_one := by
    show op F (YA F A) _ _ 0 = _
    rw [opY]; exact kh_one _
  map_add a b := by
    show op F (YA F A) _ _ 0 = _
    rw [opY, kh_add]; exact congrArg₂ (· + ·) (F.lift_gen _ _ _) (F.lift_gen _ _ _)
  map_mul a b := by
    show op F (YA F A) _ _ 0 = _
    rw [opY, kh_mul]; exact congrArg₂ (· * ·) (F.lift_gen _ _ _) (F.lift_gen _ _ _)
  map_smul c a := by
    show op F (YA F A) _ _ 0 = _
    rw [opY, kh_smul]; exact congrArg (c • ·) (F.lift_gen _ _ _)

def isoEYinv (A : KAlg k) : KAlgHom A (EX F (YA F A)) where
  toFun x := fun _ => x
  map_zero := by
    funext j
    show _ = op F (YA F A) _ _ j
    rw [opY]; exact (kh_zero _).symm
  map_one := by
    funext j
    show _ = op F (YA F A) _ _ j
    rw [opY]; exact (kh_one _).symm
  map_add a b := by
    funext j
    show _ = op F (YA F A) _ _ j
    rw [opY, kh_add]; symm; exact congrArg₂ (· + ·) (F.lift_gen _ _ _) (F.lift_gen _ _ _)
  map_mul a b := by
    funext j
    show _ = op F (YA F A) _ _ j
    rw [opY, kh_mul]; symm; exact congrArg₂ (· * ·) (F.lift_gen _ _ _) (F.lift_gen _ _ _)
  map_smul c a := by
    funext j
    show _ = op F (YA F A) _ _ j
    rw [opY, kh_smul]; symm; exact congrArg (c • ·) (F.lift_gen _ _ _)

def isoEY (A : KAlg k) : KAlgIso (EX F (YA F A)) A where
  toHom := isoEYto F A
  invHom := isoEYinv F A
  left_inv a := funext fun j => by
    show a 0 = a j
    rw [Subsingleton.elim j 0]
  right_inv _ := rfl

def isoYEto : ProdPresPShHom (YA F (EX F X)) X where
  app n a := tup F X a
  nat := fun {m n} f (a : Fin n → (EX F X).Carrier) => by
    show tup F X (fun i => (F.lift (EX F X) a).toFun (f.toFun (F.gen m i))) = _
    rw [lift_EX]
    show tup F X (fun i => op F X (f.toFun (F.gen m i)) (tup F X a)) = _
    rw [← map_lift]
    congr 1
    apply F.lift_unique
    intro i
    rw [F.lift_gen]

lemma eqv_tup {n : ℕ} (a : Fin n → X.Obj 1) : X.equivFin n (tup F X a) = a := by
  unfold tup; rw [Equiv.apply_symm_apply]

lemma tup_eqv {n : ℕ} (z : X.Obj n) : tup F X (X.equivFin n z) = z := by
  unfold tup; rw [Equiv.symm_apply_apply]

def isoYEinv : ProdPresPShHom X (YA F (EX F X)) where
  app n z := X.equivFin n z
  nat {m n} f z := by
    have h := (isoYEto F X).nat f (X.equivFin n z)
    change tup F X _ = X.map f (tup F X (X.equivFin n z)) at h
    rw [tup_eqv] at h
    rw [← h]
    exact eqv_tup F X _

def isoYE : ProdPresPShIso (YA F (EX F X)) X where
  toHom := isoYEto F X
  invHom := isoYEinv F X
  left_inv _ a := eqv_tup F X a
  right_inv _ z := tup_eqv F X z

def Yhom {A B : KAlg k} (φ : KAlgHom A B) : ProdPresPShHom (YA F A) (YA F B) where
  app _ x := fun i => φ.toFun (x i)
  nat {m _} f x := funext fun i => by
    have h : F.lift B (fun j => φ.toFun (x j)) = KAlgHom.comp φ (F.lift A x) := by
      apply F.lift_unique
      intro j
      exact (F.lift_gen B _ j).trans (congrArg φ.toFun (F.lift_gen A x j).symm)
    show φ.toFun ((F.lift A x).toFun (f.toFun (F.gen m i))) =
      (F.lift B (fun j => φ.toFun (x j))).toFun (f.toFun (F.gen m i))
    rw [h]
    rfl

variable {X}

lemma h_op {X' : ProdPresPSh F} (h : ProdPresPShHom X X') {n : ℕ} (t : (F.alg n).Carrier)
    (y : X.Obj n) : h.app 1 (op F X t y) = op F X' t (h.app n y) := h.nat (sub F t) y

lemma h_tup {X' : ProdPresPSh F} (h : ProdPresPShHom X X') {n : ℕ} (a : Fin n → X.Obj 1) :
    h.app n (tup F X a) = tup F X' (fun i => h.app 1 (a i)) := by
  symm
  apply tup_eq
  intro i
  rw [← h.nat]
  congr 1
  rw [← X.equivFin_apply, eqv_tup]

lemma h_eqv {X' : ProdPresPSh F} (h : ProdPresPShHom X X') {n : ℕ} (z : X.Obj n) :
    X'.equivFin n (h.app n z) = fun i => h.app 1 (X.equivFin n z i) := by
  conv_lhs => rw [← tup_eqv F X z]
  rw [h_tup, eqv_tup]

variable (X)

def Ehom {X' : ProdPresPSh F} (h : ProdPresPShHom X X') : KAlgHom (EX F X) (EX F X') where
  toFun := h.app 1
  map_zero := by
    show h.app 1 (op F X _ _) = op F X' _ _
    rw [h_op, h_tup]; congr 1; congr 1; funext i; exact i.elim0
  map_one := by
    show h.app 1 (op F X _ _) = op F X' _ _
    rw [h_op, h_tup]; congr 1; congr 1; funext i; exact i.elim0
  map_add a b := by
    show h.app 1 (op F X _ _) = op F X' _ _
    rw [h_op, h_tup]; congr 1; congr 1; funext i; fin_cases i <;> rfl
  map_mul a b := by
    show h.app 1 (op F X _ _) = op F X' _ _
    rw [h_op, h_tup]; congr 1; congr 1; funext i; fin_cases i <;> rfl
  map_smul c a := by
    show h.app 1 (op F X _ _) = op F X' _ _
    rw [h_op, h_tup]; congr 1; congr 1; funext i; fin_cases i; rfl

def Ys (S : SAlg k) : ProdPresSPSh F where
  level n := YA F (S.obj n)
  smap θ := Yhom F (S.map θ)
  smap_id n _ x := funext fun i => S.map_id n (x i)
  smap_comp g f _ x := funext fun i => S.map_comp g f (x i)

def Es (X : ProdPresSPSh F) : SAlg k where
  obj n := EX F (X.level n)
  map θ := Ehom F _ (X.smap θ)
  map_id n x := X.smap_id n 1 x
  map_comp g f x := X.smap_comp g f 1 x

def isoS (S : SAlg k) : SAlgIso (Es F (Ys F S)) S where
  toHom := { level := fun n => isoEYto F (S.obj n), nat := fun _ _ => rfl }
  invHom := { level := fun n => isoEYinv F (S.obj n), nat := fun _ _ => rfl }
  left_inv n x := (isoEY F (S.obj n)).left_inv x
  right_inv n y := (isoEY F (S.obj n)).right_inv y

def isoSP (X : ProdPresSPSh F) : ProdPresSPShIso (Ys F (Es F X)) X where
  toHom := { app := fun n => isoYEto F (X.level n),
             snat := fun θ _ a => (h_tup F (X.smap θ) a).symm }
  invHom := { app := fun n => isoYEinv F (X.level n),
              snat := fun θ _ z => h_eqv F (X.smap θ) z }
  left_inv n r a := (isoYE F (X.level n)).left_inv r a
  right_inv n r z := (isoYE F (X.level n)).right_inv r z

end law

section simp
variable {k : FieldData}

def δ0 : MonoMap 0 1 where
  toFun _ := 1
  mono _ _ _ := le_refl _

def δ1 : MonoMap 0 1 where
  toFun _ := 0
  mono _ _ _ := le_refl _

def σ0 : MonoMap 1 0 where
  toFun _ := 0
  mono _ _ _ := le_refl _

def toZero (n : ℕ) : MonoMap n 0 where
  toFun _ := 0
  mono _ _ _ := le_refl _

lemma comp_id0 (δ : MonoMap 0 1) : MonoMap.comp σ0 δ = MonoMap.id 0 := by
  unfold MonoMap.comp MonoMap.id
  congr 1
  funext i
  exact Subsingleton.elim (α := Fin 1) _ _

lemma ds (S : SAlg k) (δ : MonoMap 0 1) (a : (S.obj 0).Carrier) :
    (S.map δ).toFun ((S.map σ0).toFun a) = a := by
  rw [← S.map_comp, comp_id0, S.map_id]

def piIdeal (S : SAlg k) : KIdeal (S.obj 0) where
  P x := ∃ y, x = (S.map δ0).toFun y - (S.map δ1).toFun y
  zero := ⟨0, by rw [kh_zero, kh_zero, sub_self]⟩
  add := by
    rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨y + y', by rw [kh_add, kh_add]; abel⟩
  neg := by
    rintro _ ⟨y, rfl⟩
    exact ⟨-y, by rw [kh_neg, kh_neg]; abel⟩
  smul := by
    rintro c _ ⟨y, rfl⟩
    exact ⟨c • y, by rw [kh_smul, kh_smul, smul_sub]⟩
  mulL := by
    rintro a _ ⟨y, rfl⟩
    exact ⟨(S.map σ0).toFun a * y, by rw [kh_mul, kh_mul, ds, ds, mul_sub]⟩
  mulR := by
    rintro a _ ⟨y, rfl⟩
    exact ⟨y * (S.map σ0).toFun a, by rw [kh_mul, kh_mul, ds, ds, sub_mul]⟩

def pi0 (S : SAlg k) : KAlg k := quotK (piIdeal S)

def mooreC (S : SAlg k) : ChLe0 k where
  Carrier
    | 0 => (S.obj 0).Carrier
    | 1 => {x : (S.obj 0).Carrier // (piIdeal S).P x}
    | _ + 2 => PUnit
  zero
    | 0 => 0
    | 1 => ⟨0, (piIdeal S).zero⟩
    | _ + 2 => PUnit.unit
  add
    | 0, x, y => x + y
    | 1, x, y => ⟨x.1 + y.1, (piIdeal S).add _ _ x.2 y.2⟩
    | _ + 2, _, _ => PUnit.unit
  neg
    | 0, x => -x
    | 1, x => ⟨-x.1, (piIdeal S).neg _ x.2⟩
    | _ + 2, _ => PUnit.unit
  smul
    | 0, c, x => c • x
    | 1, c, x => ⟨c • x.1, (piIdeal S).smul c _ x.2⟩
    | _ + 2, _, _ => PUnit.unit
  add_assoc
    | 0, a, b, c => add_assoc a b c
    | 1, a, b, c => Subtype.ext (add_assoc a.1 b.1 c.1)
    | _ + 2, _, _, _ => rfl
  zero_add
    | 0, a => zero_add a
    | 1, a => Subtype.ext (zero_add a.1)
    | _ + 2, _ => rfl
  add_left_neg
    | 0, a => neg_add_cancel a
    | 1, a => Subtype.ext (neg_add_cancel a.1)
    | _ + 2, _ => rfl
  add_comm
    | 0, a, b => add_comm a b
    | 1, a, b => Subtype.ext (add_comm a.1 b.1)
    | _ + 2, _, _ => rfl
  smul_one
    | 0, a => one_smul _ a
    | 1, a => Subtype.ext (one_smul _ a.1)
    | _ + 2, _ => rfl
  smul_mul
    | 0, c, d, a => mul_smul c d a
    | 1, c, d, a => Subtype.ext (mul_smul c d a.1)
    | _ + 2, _, _, _ => rfl
  smul_add
    | 0, c, a, b => smul_add c a b
    | 1, c, a, b => Subtype.ext (smul_add c a.1 b.1)
    | _ + 2, _, _, _ => rfl
  add_smul
    | 0, c, d, a => add_smul c d a
    | 1, c, d, a => Subtype.ext (add_smul c d a.1)
    | _ + 2, _, _, _ => rfl
  d
    | 0, x => x.1
    | 1, _ => ⟨0, (piIdeal S).zero⟩
    | _ + 2, _ => PUnit.unit
  d_zero
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  d_add
    | 0, _, _ => rfl
    | 1, _, _ => Subtype.ext (zero_add 0).symm
    | _ + 2, _, _ => rfl
  d_smul
    | 0, _, _ => rfl
    | 1, c, _ => Subtype.ext (smul_zero c).symm
    | _ + 2, _, _ => rfl
  d_comp
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

def mooreMap (A : KAlg k) : ChLe0Hom (mooreC (constSAlg A)) (iotaAlg k A).toChLe0 where
  map
    | 0, x => x
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => rfl
    | _ + 1 => rfl
  map_add
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_smul
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_d
    | 0, y => by
        obtain ⟨x, y', hy⟩ := y
        show x = (0 : A.Carrier)
        rw [hy]
        exact sub_self _
    | _ + 1, _ => rfl

lemma moore_qi (A : KAlg k) : IsQuasiIso (mooreMap A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨y, PUnit.unit, ?_⟩
    exact (@add_neg_cancel A.Carrier _ y).symm
  · rintro x ⟨_, hx⟩
    refine ⟨⟨0, (piIdeal (constSAlg A)).zero⟩, ?_⟩
    exact hx
  · intro n y _
    exact ⟨(mooreC (constSAlg A)).zero (n + 1), (mooreC (constSAlg A)).d_zero n, PUnit.unit, rfl⟩
  · intro n x hx _
    rcases n with _ | n
    · refine ⟨PUnit.unit, ?_⟩
      apply Subtype.ext
      exact hx.symm
    · exact ⟨PUnit.unit, rfl⟩

theorem part4b (A B : KAlg k) :
    (∀ f g : KAlgHom A B, constSAlgHom f = constSAlgHom g → f = g) ∧
    (∀ φ : SAlgHom (constSAlg A) (constSAlg B), ∃ f : KAlgHom A B, constSAlgHom f = φ) := by
  constructor
  · intro f g h
    exact congrArg (fun φ : SAlgHom (constSAlg A) (constSAlg B) => φ.level 0) h
  · rintro ⟨lv, hnat⟩
    refine ⟨lv 0, ?_⟩
    have h : (fun _ => lv 0) = lv := by
      funext n
      apply kh_ext
      intro x
      exact (hnat (toZero n) x).symm
    unfold constSAlgHom
    congr 1

theorem part4c : ∃ (pi0 : SAlg k → KAlg k) (q : ∀ S, KAlgHom (S.obj 0) (pi0 S))
         (moore : SAlg k → ChLe0 k) (e0 : ∀ S, (S.obj 0).Carrier ≃ (moore S).Carrier 0),
        (∀ (S : SAlg k) (A : KAlg k) (φ : SAlgHom S (constSAlg A)),
          ∃! ψ : KAlgHom (pi0 S) A, ∀ x, ψ.toFun ((q S).toFun x) = (φ.level 0).toFun x) ∧
        (∀ A : KAlg k, Nonempty (KAlgIso (pi0 (constSAlg A)) A)) ∧
        (∀ S : SAlg k,
          (∀ y : (pi0 S).Carrier, ∃ x : (S.obj 0).Carrier, (q S).toFun x = y) ∧
          (∀ x : (S.obj 0).Carrier, (q S).toFun x = (pi0 S).zero ↔
            IsCoboundary (moore S) 0 (e0 S x))) ∧
        (∀ A : KAlg k, ∃ φ : ChLe0Hom (moore (constSAlg A)) (iotaAlg k A).toChLe0,
          IsQuasiIso φ) := by
  refine ⟨pi0, fun S => qHom (piIdeal S), mooreC, fun S => Equiv.refl _, ?_, ?_, ?_, ?_⟩
  · intro S A φ
    have kill : ∀ x, (piIdeal S).P x → (φ.level 0).toFun x = 0 := by
      rintro _ ⟨y, rfl⟩
      rw [kh_sub, φ.nat δ0 y, φ.nat δ1 y]
      exact sub_self _
    refine ⟨qLift (piIdeal S) (φ.level 0) kill, fun _ => rfl, ?_⟩
    intro ψ hψ
    exact quot_ext _ (fun x => hψ x)
  · intro A
    have kill : ∀ x, (piIdeal (constSAlg A)).P x → (KAlgHom.id A).toFun x = 0 := by
      rintro _ ⟨y, rfl⟩
      exact sub_self _
    exact ⟨⟨qLift _ (KAlgHom.id A) kill, qHom _, by rintro ⟨x⟩; rfl, fun _ => rfl⟩⟩
  · intro S
    refine ⟨q_surj _, fun x => (q_zero_iff _ x).trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, ?_⟩⟩
    rintro ⟨⟨z, hz⟩, e⟩
    have e' : z = x := e
    subst e'
    exact hz
  · intro A
    exact ⟨mooreMap A, moore_qi A⟩

end simp

end OMA.X188w6C

open OMA.X188w6C in
theorem OMA.solution : type_of% @OMA.S_mo_414950.main := by
  intro k
  refine ⟨part1a, part1b, part1c, part1d, part2a, part2b, part2c, FS k, ?_, ?_, part4b, part4c⟩
  · exact ⟨YA (FS k), EX (FS k), fun A => ⟨isoEY (FS k) A⟩, fun X => ⟨isoYE (FS k) X⟩⟩
  · exact ⟨Ys (FS k), Es (FS k), fun S => ⟨isoS (FS k) S⟩, fun X => ⟨isoSP (FS k) X⟩⟩
