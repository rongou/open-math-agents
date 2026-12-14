import Mathlib.Logic.Equiv.Defs

/-!
# MO-416300: Derived category of dg modules vs. graded modules over a formal dg-algebra

Formalization of the comparison between complexes of graded R-modules Ch(R-grmod)
(and their derived category via quasi-isomorphism roofs) and dg-modules R-dgmod over
a positively-graded commutative algebra R regarded as a formal dg-algebra (d_R = 0).

- Part 1 constructs the canonical totalization functor Tot : Ch(R-grmod) -> R-dgmod
  with Koszul sign (-1)^q on internal degree q, and proves for every graded ring R:
  (a) Tot sends valid bigraded complexes to valid dg-modules over (R, d_R = 0);
  (b) Tot is functorial (preserves id and composition) and preserves chain homotopies;
  (c) Tot both preserves and reflects quasi-isomorphisms (hence descends conservatively
      to derived categories);
  (d) Tot canonically collapses the shear shift M[1]<-1> via a natural dg-module
      isomorphism Tot(M) ~= Tot(M[1]<-1>).
- Part 2 gives the positive witness explaining the inclusion intuition: on complexes
  concentrated in a single internal degree (q = 0), Tot is fully faithful (bijective
  on morphisms).
- Part 3 gives the negative witness over the formal Koszul polynomial algebra Z[x]
  (deg x = 1, d_R = 0): the shifted augmentation modules Z[1] and Z<1> have isomorphic
  totalizations in Z[x]-dgmod, yet possess no quasi-isomorphism roof Z[1] <-~ X ->~ Z<1>
  in Ch(Z[x]-grmod), showing Tot is neither essentially injective nor full on D^b.
-/

namespace OMA.S_mo_416300

structure RawAbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car

structure IsAbGrp (A : RawAbGrp) : Prop where
  add_assoc : ∀ x y z : A.car, A.add (A.add x y) z = A.add x (A.add y z)
  zero_add : ∀ x : A.car, A.add A.zero x = x
  add_neg : ∀ x : A.car, A.add x (A.neg x) = A.zero
  add_comm : ∀ x y : A.car, A.add x y = A.add y x

def signAct (A : RawAbGrp) (k : Int) (x : A.car) : A.car :=
  if k % 2 = 0 then x else A.neg x

structure RawGrRing where
  deg : Int → RawAbGrp
  one : (deg 0).car
  mul : ∀ (i j k : Int), i + j = k → (deg i).car → (deg j).car → (deg k).car

structure IsGrRing (R : RawGrRing) : Prop where
  isAb : ∀ i : Int, IsAbGrp (R.deg i)
  mul_add_left : ∀ (i j k : Int) (h : i + j = k) (a₁ a₂ : (R.deg i).car) (b : (R.deg j).car),
    R.mul i j k h ((R.deg i).add a₁ a₂) b = (R.deg k).add (R.mul i j k h a₁ b) (R.mul i j k h a₂ b)
  mul_add_right : ∀ (i j k : Int) (h : i + j = k) (a : (R.deg i).car) (b₁ b₂ : (R.deg j).car),
    R.mul i j k h a ((R.deg j).add b₁ b₂) = (R.deg k).add (R.mul i j k h a b₁) (R.mul i j k h a b₂)
  mul_assoc : ∀ (i j k ij jk ijk : Int) (hij : i + j = ij) (hjk : j + k = jk)
    (h1 : ij + k = ijk) (h2 : i + jk = ijk)
    (a : (R.deg i).car) (b : (R.deg j).car) (c : (R.deg k).car),
    R.mul ij k ijk h1 (R.mul i j ij hij a b) c = R.mul i jk ijk h2 a (R.mul j k jk hjk b c)
  one_mul : ∀ (i : Int) (h : 0 + i = i) (a : (R.deg i).car), R.mul 0 i i h R.one a = a
  mul_one : ∀ (i : Int) (h : i + 0 = i) (a : (R.deg i).car), R.mul i 0 i h a R.one = a
  mul_proof_irrel : ∀ (i j k : Int) (h₁ h₂ : i + j = k) (a : (R.deg i).car) (b : (R.deg j).car),
    R.mul i j k h₁ a b = R.mul i j k h₂ a b

/-! ## Complexes of graded R-modules (bigraded: p = cohomological, q = internal) -/

structure RawBiGrComplex (R : RawGrRing) where
  comp : Int → Int → RawAbGrp
  act : ∀ (i p q q' : Int), i + q = q' → (R.deg i).car → (comp p q).car → (comp p q').car
  d : ∀ (p p' q : Int), p + 1 = p' → (comp p q).car → (comp p' q).car

structure IsBiGrComplex {R : RawGrRing} (M : RawBiGrComplex R) : Prop where
  isAb : ∀ p q : Int, IsAbGrp (M.comp p q)
  act_add_left : ∀ (i p q q' : Int) (h : i + q = q') (r₁ r₂ : (R.deg i).car) (x : (M.comp p q).car),
    M.act i p q q' h ((R.deg i).add r₁ r₂) x =
      (M.comp p q').add (M.act i p q q' h r₁ x) (M.act i p q q' h r₂ x)
  act_add_right : ∀ (i p q q' : Int) (h : i + q = q') (r : (R.deg i).car) (x y : (M.comp p q).car),
    M.act i p q q' h r ((M.comp p q).add x y) =
      (M.comp p q').add (M.act i p q q' h r x) (M.act i p q q' h r y)
  act_mul : ∀ (i j ij p q jq ijq : Int) (hij : i + j = ij) (hjq : j + q = jq)
    (h1 : ij + q = ijq) (h2 : i + jq = ijq)
    (r : (R.deg i).car) (s : (R.deg j).car) (x : (M.comp p q).car),
    M.act ij p q ijq h1 (R.mul i j ij hij r s) x =
      M.act i p jq ijq h2 r (M.act j p q jq hjq s x)
  act_one : ∀ (p q : Int) (h : 0 + q = q) (x : (M.comp p q).car),
    M.act 0 p q q h R.one x = x
  d_add : ∀ (p p' q : Int) (h : p + 1 = p') (x y : (M.comp p q).car),
    M.d p p' q h ((M.comp p q).add x y) = (M.comp p' q).add (M.d p p' q h x) (M.d p p' q h y)
  d_act : ∀ (i p p' q q' : Int) (hp : p + 1 = p') (hq : i + q = q')
    (r : (R.deg i).car) (x : (M.comp p q).car),
    M.d p p' q' hp (M.act i p q q' hq r x) = M.act i p' q q' hq r (M.d p p' q hp x)
  d_sq : ∀ (p p' p'' q : Int) (h1 : p + 1 = p') (h2 : p' + 1 = p'') (x : (M.comp p q).car),
    M.d p' p'' q h2 (M.d p p' q h1 x) = (M.comp p'' q).zero

structure BiGrHom {R : RawGrRing} (M N : RawBiGrComplex R) where
  fn : ∀ p q : Int, (M.comp p q).car → (N.comp p q).car

structure IsBiGrHom {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N) : Prop where
  map_add : ∀ (p q : Int) (x y : (M.comp p q).car),
    f.fn p q ((M.comp p q).add x y) = (N.comp p q).add (f.fn p q x) (f.fn p q y)
  map_act : ∀ (i p q q' : Int) (h : i + q = q') (r : (R.deg i).car) (x : (M.comp p q).car),
    f.fn p q' (M.act i p q q' h r x) = N.act i p q q' h r (f.fn p q x)
  map_d : ∀ (p p' q : Int) (h : p + 1 = p') (x : (M.comp p q).car),
    f.fn p' q (M.d p p' q h x) = N.d p p' q h (f.fn p q x)

def biGrId {R : RawGrRing} (M : RawBiGrComplex R) : BiGrHom M M :=
  ⟨fun _ _ x => x⟩

def biGrComp {R : RawGrRing} {M N P : RawBiGrComplex R}
    (g : BiGrHom N P) (f : BiGrHom M N) : BiGrHom M P :=
  ⟨fun p q x => g.fn p q (f.fn p q x)⟩

def IsBiGrHomotopic {R : RawGrRing} {M N : RawBiGrComplex R} (f g : BiGrHom M N) : Prop :=
  ∃ h : ∀ (p p' q : Int), p' + 1 = p → (M.comp p q).car → (N.comp p' q).car,
    (∀ (p p' q : Int) (hp : p' + 1 = p) (x y : (M.comp p q).car),
      h p p' q hp ((M.comp p q).add x y) = (N.comp p' q).add (h p p' q hp x) (h p p' q hp y)) ∧
    (∀ (i p p' q q' : Int) (hp : p' + 1 = p) (hq : i + q = q') (r : (R.deg i).car) (x : (M.comp p q).car),
      h p p' q' hp (M.act i p q q' hq r x) = N.act i p' q q' hq r (h p p' q hp x)) ∧
    (∀ (p pm pp q : Int) (hpm : pm + 1 = p) (hpp : p + 1 = pp) (x : (M.comp p q).car),
      (N.comp p q).add (f.fn p q x) ((N.comp p q).neg (g.fn p q x)) =
        (N.comp p q).add (N.d pm p q hpm (h p pm q hpm x)) (h pp p q hpp (M.d p pp q hpp x)))

def IsBiGrQuasiIso {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N) : Prop :=
  IsBiGrHom f ∧
  (∀ (p pm pp q : Int) (hpm : pm + 1 = p) (hpp : p + 1 = pp) (x : (M.comp p q).car),
    M.d p pp q hpp x = (M.comp pp q).zero →
    (∃ w : (N.comp pm q).car, f.fn p q x = N.d pm p q hpm w) →
    ∃ u : (M.comp pm q).car, x = M.d pm p q hpm u) ∧
  (∀ (p pm pp q : Int) (hpm : pm + 1 = p) (hpp : p + 1 = pp) (y : (N.comp p q).car),
    N.d p pp q hpp y = (N.comp pp q).zero →
    ∃ x : (M.comp p q).car, ∃ w : (N.comp pm q).car,
      M.d p pp q hpp x = (M.comp pp q).zero ∧
      (N.comp p q).add y ((N.comp p q).neg (f.fn p q x)) = N.d pm p q hpm w)

/-! ## DG-modules over the formal dg-algebra (R, d_R = 0) -/

structure RawDgMod (R : RawGrRing) where
  comp : Int → RawAbGrp
  act : ∀ (i n m : Int), i + n = m → (R.deg i).car → (comp n).car → (comp m).car
  d : ∀ (n m : Int), n + 1 = m → (comp n).car → (comp m).car

structure IsDgMod {R : RawGrRing} (A : RawDgMod R) : Prop where
  isAb : ∀ n : Int, IsAbGrp (A.comp n)
  act_add_left : ∀ (i n m : Int) (h : i + n = m) (r₁ r₂ : (R.deg i).car) (x : (A.comp n).car),
    A.act i n m h ((R.deg i).add r₁ r₂) x =
      (A.comp m).add (A.act i n m h r₁ x) (A.act i n m h r₂ x)
  act_add_right : ∀ (i n m : Int) (h : i + n = m) (r : (R.deg i).car) (x y : (A.comp n).car),
    A.act i n m h r ((A.comp n).add x y) =
      (A.comp m).add (A.act i n m h r x) (A.act i n m h r y)
  act_mul : ∀ (i j ij n jn ijn : Int) (hij : i + j = ij) (hjn : j + n = jn)
    (h1 : ij + n = ijn) (h2 : i + jn = ijn)
    (r : (R.deg i).car) (s : (R.deg j).car) (x : (A.comp n).car),
    A.act ij n ijn h1 (R.mul i j ij hij r s) x =
      A.act i jn ijn h2 r (A.act j n jn hjn s x)
  act_one : ∀ (n : Int) (h : 0 + n = n) (x : (A.comp n).car),
    A.act 0 n n h R.one x = x
  d_add : ∀ (n m : Int) (h : n + 1 = m) (x y : (A.comp n).car),
    A.d n m h ((A.comp n).add x y) = (A.comp m).add (A.d n m h x) (A.d n m h y)
  d_leibniz : ∀ (i n m n' m' : Int) (hn : n + 1 = n') (hm : m + 1 = m')
    (ha : i + n = m) (ha' : i + n' = m') (r : (R.deg i).car) (x : (A.comp n).car),
    A.d m m' hm (A.act i n m ha r x) =
      signAct (A.comp m') i (A.act i n' m' ha' r (A.d n n' hn x))
  d_sq : ∀ (n m k : Int) (h1 : n + 1 = m) (h2 : m + 1 = k) (x : (A.comp n).car),
    A.d m k h2 (A.d n m h1 x) = (A.comp k).zero

structure DgHom {R : RawGrRing} (A B : RawDgMod R) where
  fn : ∀ n : Int, (A.comp n).car → (B.comp n).car

structure IsDgHom {R : RawGrRing} {A B : RawDgMod R} (f : DgHom A B) : Prop where
  map_add : ∀ (n : Int) (x y : (A.comp n).car),
    f.fn n ((A.comp n).add x y) = (B.comp n).add (f.fn n x) (f.fn n y)
  map_act : ∀ (i n m : Int) (h : i + n = m) (r : (R.deg i).car) (x : (A.comp n).car),
    f.fn m (A.act i n m h r x) = B.act i n m h r (f.fn n x)
  map_d : ∀ (n m : Int) (h : n + 1 = m) (x : (A.comp n).car),
    f.fn m (A.d n m h x) = B.d n m h (f.fn n x)

def dgId {R : RawGrRing} (A : RawDgMod R) : DgHom A A :=
  ⟨fun _ x => x⟩

def dgComp {R : RawGrRing} {A B C : RawDgMod R} (g : DgHom B C) (f : DgHom A B) : DgHom A C :=
  ⟨fun n x => g.fn n (f.fn n x)⟩

def IsDgIso {R : RawGrRing} {A B : RawDgMod R} (f : DgHom A B) : Prop :=
  IsDgHom f ∧ ∃ g : DgHom B A, IsDgHom g ∧
    (∀ (n : Int) (x : (A.comp n).car), g.fn n (f.fn n x) = x) ∧
    (∀ (n : Int) (y : (B.comp n).car), f.fn n (g.fn n y) = y)

def IsDgHomotopic {R : RawGrRing} {A B : RawDgMod R} (f g : DgHom A B) : Prop :=
  ∃ h : ∀ (n m : Int), m + 1 = n → (A.comp n).car → (B.comp m).car,
    (∀ (n m : Int) (hn : m + 1 = n) (x y : (A.comp n).car),
      h n m hn ((A.comp n).add x y) = (B.comp m).add (h n m hn x) (h n m hn y)) ∧
    (∀ (i n m n' m' : Int) (hn : m + 1 = n) (hn' : m' + 1 = n')
      (ha : i + n = n') (hb : i + m = m') (r : (R.deg i).car) (x : (A.comp n).car),
      h n' m' hn' (A.act i n n' ha r x) = signAct (B.comp m') i (B.act i m m' hb r (h n m hn x))) ∧
    (∀ (n nm np : Int) (hnm : nm + 1 = n) (hnp : n + 1 = np) (x : (A.comp n).car),
      (B.comp n).add (f.fn n x) ((B.comp n).neg (g.fn n x)) =
        (B.comp n).add (B.d nm n hnm (h n nm hnm x)) (h np n hnp (A.d n np hnp x)))

def IsDgQuasiIso {R : RawGrRing} {A B : RawDgMod R} (f : DgHom A B) : Prop :=
  IsDgHom f ∧
  (∀ (n nm np : Int) (hnm : nm + 1 = n) (hnp : n + 1 = np) (x : (A.comp n).car),
    A.d n np hnp x = (A.comp np).zero →
    (∃ w : (B.comp nm).car, f.fn n x = B.d nm n hnm w) →
    ∃ u : (A.comp nm).car, x = A.d nm n hnm u) ∧
  (∀ (n nm np : Int) (hnm : nm + 1 = n) (hnp : n + 1 = np) (y : (B.comp n).car),
    B.d n np hnp y = (B.comp np).zero →
    ∃ x : (A.comp n).car, ∃ w : (B.comp nm).car,
      A.d n np hnp x = (A.comp np).zero ∧
      (B.comp n).add y ((B.comp n).neg (f.fn n x)) = B.d nm n hnm w)

/-! ## Canonical Totalization Functor and Shifts -/

def totComp {R : RawGrRing} (M : RawBiGrComplex R) (n : Int) : RawAbGrp where
  car := ∀ p q : Int, p + q = n → (M.comp p q).car
  zero p q _ := (M.comp p q).zero
  add x y p q h := (M.comp p q).add (x p q h) (y p q h)
  neg x p q h := (M.comp p q).neg (x p q h)

def totMod {R : RawGrRing} (M : RawBiGrComplex R) : RawDgMod R where
  comp n := totComp M n
  act i n _m h r x p q hpq :=
    M.act i p (q - i) q ((Int.add_comm i (q - i)).trans (Int.sub_add_cancel q i)) r
      (x p (q - i)
        ((Int.add_sub_assoc p q i).symm.trans
          ((congrArg (· - i) (hpq.trans h.symm)).trans
            ((congrArg (· - i) (Int.add_comm i n)).trans (Int.add_sub_cancel n i)))))
  d n _m h x p q hpq :=
    signAct (M.comp p q) q
      (M.d (p - 1) p q (Int.sub_add_cancel p 1)
        (x (p - 1) q
          ((congrArg (· + q) (@Int.sub_eq_add_neg p 1)).trans
            ((Int.add_right_comm p (-1) q).trans
              ((@Int.sub_eq_add_neg (p + q) 1).symm.trans
                ((congrArg (· - 1) (hpq.trans h.symm)).trans (Int.add_sub_cancel n 1)))))))

def totMap {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N) :
    DgHom (totMod M) (totMod N) where
  fn _ x p q hpq := f.fn p q (x p q hpq)

def shiftCoh {R : RawGrRing} (M : RawBiGrComplex R) : RawBiGrComplex R where
  comp p q := M.comp (p + 1) q
  act i p q q' h r x := M.act i (p + 1) q q' h r x
  d p p' q h x := (M.comp (p' + 1) q).neg (M.d (p + 1) (p' + 1) q (congrArg (· + 1) h) x)

def shiftIntNeg {R : RawGrRing} (M : RawBiGrComplex R) : RawBiGrComplex R where
  comp p q := M.comp p (q - 1)
  act i p q q' h r x := M.act i p (q - 1) (q' - 1)
    ((Int.add_sub_assoc i q 1).symm.trans (congrArg (· - 1) h)) r x
  d p p' q h x := M.d p p' (q - 1) h x

def shiftIntPos {R : RawGrRing} (M : RawBiGrComplex R) : RawBiGrComplex R where
  comp p q := M.comp p (q + 1)
  act i p q q' h r x := M.act i p (q + 1) (q' + 1)
    ((Int.add_assoc i q 1).symm.trans (congrArg (· + 1) h)) r x
  d p p' q h x := M.d p p' (q + 1) h x

def shearComplex {R : RawGrRing} (M : RawBiGrComplex R) : RawBiGrComplex R :=
  shiftCoh (shiftIntNeg M)

def shearIso {R : RawGrRing} (M : RawBiGrComplex R) :
    DgHom (totMod M) (totMod (shearComplex M)) where
  fn _ x p q hpq :=
    x (p + 1) (q - 1)
      ((Int.add_assoc p 1 (q - 1)).trans
        ((congrArg (p + ·) ((Int.add_comm 1 (q - 1)).trans (Int.sub_add_cancel q 1))).trans hpq))

/-! ## Concrete Formal Koszul Algebra Z[x] (deg x = 1, d_R = 0) and Augmentation Module Z -/

abbrev zeroAbGrp : RawAbGrp where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit

abbrev intAbGrp : RawAbGrp where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg

def polyDeg (i : Int) : RawAbGrp :=
  match i with
  | Int.ofNat _ => intAbGrp
  | Int.negSucc _ => zeroAbGrp

def polyGrRing : RawGrRing where
  deg := polyDeg
  one := (1 : Int)
  mul i j k _ a b :=
    match i, j, k, a, b with
    | Int.ofNat _, Int.ofNat _, Int.ofNat _, a, b => Int.mul a b
    | _, _, k, _, _ => (polyDeg k).zero

def augComp (p q : Int) : RawAbGrp :=
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => intAbGrp
  | _, _ => zeroAbGrp

def augMod : RawBiGrComplex polyGrRing where
  comp := augComp
  act i p q q' _ r x :=
    match i, p, q, q', r, x with
    | Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, r, x => Int.mul r x
    | _, p, _, q', _, _ => (augComp p q').zero
  d _ p' q _ _ := (augComp p' q).zero

/-! ## Main Theorem Statement -/

def part1_comparison_functor : Prop :=
  ∀ (R : RawGrRing), IsGrRing R →
    (∀ M : RawBiGrComplex R, IsBiGrComplex M → IsDgMod (totMod M)) ∧
    (∀ (M N : RawBiGrComplex R) (f : BiGrHom M N),
      IsBiGrComplex M → IsBiGrComplex N → IsBiGrHom f → IsDgHom (totMap f)) ∧
    (∀ (M : RawBiGrComplex R), totMap (biGrId M) = dgId (totMod M)) ∧
    (∀ (M N P : RawBiGrComplex R) (g : BiGrHom N P) (f : BiGrHom M N),
      totMap (biGrComp g f) = dgComp (totMap g) (totMap f)) ∧
    (∀ (M N : RawBiGrComplex R) (f g : BiGrHom M N),
      IsBiGrComplex M → IsBiGrComplex N → IsBiGrHomotopic f g →
      IsDgHomotopic (totMap f) (totMap g)) ∧
    (∀ (M N : RawBiGrComplex R) (f : BiGrHom M N),
      IsBiGrComplex M → IsBiGrComplex N →
      (IsBiGrQuasiIso f ↔ IsDgQuasiIso (totMap f))) ∧
    (∀ (M : RawBiGrComplex R), IsBiGrComplex M → IsDgIso (shearIso M))

def part2_fixed_internal_full_faithfulness : Prop :=
  ∀ (R : RawGrRing) (M N : RawBiGrComplex R),
    IsGrRing R → IsBiGrComplex M → IsBiGrComplex N →
    (∀ (p q : Int), q ≠ 0 → ∀ x : (M.comp p q).car, x = (M.comp p q).zero) →
    (∀ (p q : Int), q ≠ 0 → ∀ y : (N.comp p q).car, y = (N.comp p q).zero) →
    (∀ (f₁ f₂ : BiGrHom M N), totMap f₁ = totMap f₂ → f₁ = f₂) ∧
    (∀ g : DgHom (totMod M) (totMod N), IsDgHom g →
      ∃ f : BiGrHom M N, IsBiGrHom f ∧ totMap f = g)

def part3_non_inclusion_witness : Prop :=
  IsGrRing polyGrRing ∧
  IsBiGrComplex augMod ∧
  IsBiGrComplex (shiftCoh augMod) ∧
  IsBiGrComplex (shiftIntPos augMod) ∧
  (∃ iso : DgHom (totMod (shiftCoh augMod)) (totMod (shiftIntPos augMod)), IsDgIso iso) ∧
  ¬ ∃ (X : RawBiGrComplex polyGrRing)
      (s : BiGrHom X (shiftCoh augMod))
      (t : BiGrHom X (shiftIntPos augMod)),
      IsBiGrComplex X ∧ IsBiGrQuasiIso s ∧ IsBiGrQuasiIso t

theorem main :
    part1_comparison_functor ∧
    part2_fixed_internal_full_faithfulness ∧
    part3_non_inclusion_witness := by
  sorry

end OMA.S_mo_416300
