import Mathlib.Logic.Equiv.Defs

/-!
# MO-432598: Bar constructions and pushouts

Formalization of the behavior of the reduced bar construction B(A) of augmented
associative algebras (represented equivalently by their augmentation ideals, i.e.,
non-unital associative rings) under pushouts:

- Part 1 constructs the reduced bar complex B_n(A) = A^{\otimes n} (n >= 1) with bar
  differential b_n : B_{n+1}(A) -> B_n(A) for every augmented algebra A, and proves:
  (a) b_n is well-defined on the multilinear tensor quotient and satisfies b_n o b_{n+1} = 0;
  (b) B is functorial (preserves id and composition) and B(f) is a chain map;
  (c) Positive general pushout theorem in degree 1: for EVERY pushout square
      A <- C -> B with pushout P in augmented algebras, the induced square on
      H_1(B(-)) = A / A^2 IS a pushout of abelian groups (via left adjointness to
      square-zero algebras).
- Part 2 gives the positive coproduct witness: for the pushout over the ground ring
  (C = 0), Z[x] * Z[y] = Z<x, y> is the pushout of Z[x] <- Z -> Z[y], and H_2(B(-))
  vanishes on both summands and on their free product Z<x, y>.
- Part 3 gives the sharp negative non-example: for the span
  Z <- Z[t] -> Z[x] (t |-> 0, t |-> x^2), the pushout in augmented algebras is
  P = Z[x]/(x^2), yet:
  (a) H_2(B(Z)) = H_2(B(Z[t])) = H_2(B(Z[x])) = 0, while H_2(B(P)) is nonzero
      (witnessed by the bar 2-cycle [x | x] which is not a boundary);
  (b) Even for the strict pushout of bar complexes Q = B(Z) \amalg_{B(Z[t])} B(Z[x]),
      the canonical comparison chain map Q -> B(P) is NOT a quasi-isomorphism:
      the nonzero 3-cycle [x | x | x] in H_3(B(P)) has no preimage cycle in Q_3.
-/

namespace OMA.S_mo_432598

/-! ## Abelian groups and non-unital associative rings (augmentation ideals) -/

structure RawAbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car

structure IsAbGrp (G : RawAbGrp) : Prop where
  add_assoc : ∀ x y z : G.car, G.add (G.add x y) z = G.add x (G.add y z)
  zero_add : ∀ x : G.car, G.add G.zero x = x
  add_neg : ∀ x : G.car, G.add x (G.neg x) = G.zero
  add_comm : ∀ x y : G.car, G.add x y = G.add y x

structure AbHom (G H : RawAbGrp) where
  fn : G.car → H.car

structure IsAbHom {G H : RawAbGrp} (f : AbHom G H) : Prop where
  map_add : ∀ x y : G.car, f.fn (G.add x y) = H.add (f.fn x) (f.fn y)

def IsAbPushout {C A B P : RawAbGrp}
    (f : AbHom C A) (g : AbHom C B) (iA : AbHom A P) (iB : AbHom B P) : Prop :=
  IsAbHom f ∧ IsAbHom g ∧ IsAbHom iA ∧ IsAbHom iB ∧
  (∀ c : C.car, iA.fn (f.fn c) = iB.fn (g.fn c)) ∧
  (∀ (D : RawAbGrp), IsAbGrp D →
    ∀ (uA : AbHom A D) (uB : AbHom B D),
      IsAbHom uA → IsAbHom uB →
      (∀ c : C.car, uA.fn (f.fn c) = uB.fn (g.fn c)) →
      ∃! u : AbHom P D, IsAbHom u ∧
        (∀ a : A.car, u.fn (iA.fn a) = uA.fn a) ∧
        (∀ b : B.car, u.fn (iB.fn b) = uB.fn b))

structure RawRng where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car
  mul : car → car → car

structure IsRng (A : RawRng) : Prop where
  add_assoc : ∀ x y z : A.car, A.add (A.add x y) z = A.add x (A.add y z)
  zero_add : ∀ x : A.car, A.add A.zero x = x
  add_neg : ∀ x : A.car, A.add x (A.neg x) = A.zero
  add_comm : ∀ x y : A.car, A.add x y = A.add y x
  mul_assoc : ∀ x y z : A.car, A.mul (A.mul x y) z = A.mul x (A.mul y z)
  mul_add_left : ∀ x y z : A.car, A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z)
  mul_add_right : ∀ x y z : A.car, A.mul x (A.add y z) = A.add (A.mul x y) (A.mul x z)

structure RngHom (A B : RawRng) where
  fn : A.car → B.car

structure IsRngHom {A B : RawRng} (f : RngHom A B) : Prop where
  map_add : ∀ x y : A.car, f.fn (A.add x y) = B.add (f.fn x) (f.fn y)
  map_mul : ∀ x y : A.car, f.fn (A.mul x y) = B.mul (f.fn x) (f.fn y)

def rngId (A : RawRng) : RngHom A A :=
  ⟨fun x => x⟩

def rngComp {A B C : RawRng} (g : RngHom B C) (f : RngHom A B) : RngHom A C :=
  ⟨fun x => g.fn (f.fn x)⟩

def IsRngPushout {C A B P : RawRng}
    (f : RngHom C A) (g : RngHom C B) (iA : RngHom A P) (iB : RngHom B P) : Prop :=
  IsRngHom f ∧ IsRngHom g ∧ IsRngHom iA ∧ IsRngHom iB ∧
  (∀ c : C.car, iA.fn (f.fn c) = iB.fn (g.fn c)) ∧
  (∀ (D : RawRng), IsRng D →
    ∀ (uA : RngHom A D) (uB : RngHom B D),
      IsRngHom uA → IsRngHom uB →
      (∀ c : C.car, uA.fn (f.fn c) = uB.fn (g.fn c)) →
      ∃! u : RngHom P D, IsRngHom u ∧
        (∀ a : A.car, u.fn (iA.fn a) = uA.fn a) ∧
        (∀ b : B.car, u.fn (iB.fn b) = uB.fn b))

/-! ## Reduced Bar Complex B_n(A) = A^{\otimes n} (n >= 1) and Bar Homology -/

def updateFin {α : Type} {n : Nat} (t : Fin n → α) (i : Fin n) (v : α) (j : Fin n) : α :=
  if j.val = i.val then v else t j

inductive BarExpr (A : RawRng) (n : Nat) : Type
  | zero : BarExpr A n
  | pure : (Fin n → A.car) → BarExpr A n
  | add : BarExpr A n → BarExpr A n → BarExpr A n
  | neg : BarExpr A n → BarExpr A n

inductive BarRel (A : RawRng) (n : Nat) : BarExpr A n → BarExpr A n → Prop
  | add_assoc (x y z : BarExpr A n) :
      BarRel A n (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x : BarExpr A n) :
      BarRel A n (.add .zero x) x
  | add_neg (x : BarExpr A n) :
      BarRel A n (.add x (.neg x)) .zero
  | add_comm (x y : BarExpr A n) :
      BarRel A n (.add x y) (.add y x)
  | add_congr_left {x₁ x₂ : BarExpr A n} (y : BarExpr A n) :
      BarRel A n x₁ x₂ → BarRel A n (.add x₁ y) (.add x₂ y)
  | add_congr_right (x : BarExpr A n) {y₁ y₂ : BarExpr A n} :
      BarRel A n y₁ y₂ → BarRel A n (.add x y₁) (.add x y₂)
  | neg_congr {x₁ x₂ : BarExpr A n} :
      BarRel A n x₁ x₂ → BarRel A n (.neg x₁) (.neg x₂)
  | multilin_add (i : Fin n) (t : Fin n → A.car) (a b : A.car) :
      BarRel A n (.pure (updateFin t i (A.add a b)))
                 (.add (.pure (updateFin t i a)) (.pure (updateFin t i b)))

inductive BarEq (A : RawRng) (n : Nat) : BarExpr A n → BarExpr A n → Prop
  | step {x y : BarExpr A n} : BarRel A n x y → BarEq A n x y
  | refl (x : BarExpr A n) : BarEq A n x x
  | symm {x y : BarExpr A n} : BarEq A n x y → BarEq A n y x
  | trans {x y z : BarExpr A n} : BarEq A n x y → BarEq A n y z → BarEq A n x z

def contractTuple (A : RawRng) {n : Nat} (i : Fin (n + 1))
    (t : Fin (n + 2) → A.car) (j : Fin (n + 1)) : A.car :=
  if j.val < i.val then
    t ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 1))⟩
  else if j.val = i.val then
    A.mul (t ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (n + 1))⟩)
          (t ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  else
    t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

def barDiffSum (A : RawRng) {n : Nat} (t : Fin (n + 2) → A.car) :
    (k : Nat) → k ≤ n + 1 → BarExpr A (n + 1)
  | 0, _ => .zero
  | k + 1, hk =>
    let term := BarExpr.pure (contractTuple A ⟨k, hk⟩ t)
    let signed := if k % 2 = 0 then term else BarExpr.neg term
    BarExpr.add (barDiffSum A t k (Nat.le_of_lt hk)) signed

def barDiff (A : RawRng) (n : Nat) : BarExpr A (n + 2) → BarExpr A (n + 1)
  | .zero => .zero
  | .pure t => barDiffSum A t (n + 1) (Nat.le_refl (n + 1))
  | .add x y => .add (barDiff A n x) (barDiff A n y)
  | .neg x => .neg (barDiff A n x)

def barMap {A B : RawRng} (f : RngHom A B) (n : Nat) : BarExpr A n → BarExpr B n
  | .zero => .zero
  | .pure t => .pure (fun i => f.fn (t i))
  | .add x y => .add (barMap f n x) (barMap f n y)
  | .neg x => .neg (barMap f n x)

def IsBarCycle (A : RawRng) (n : Nat) (x : BarExpr A (n + 2)) : Prop :=
  BarEq A (n + 1) (barDiff A n x) .zero

def IsBarBoundary (A : RawRng) (n : Nat) (x : BarExpr A (n + 1)) : Prop :=
  ∃ y : BarExpr A (n + 2), BarEq A (n + 1) (barDiff A n y) x

def BarH2Zero (A : RawRng) : Prop :=
  ∀ x : BarExpr A 2, IsBarCycle A 0 x → IsBarBoundary A 1 x

/-! ## H_1(B(A)) = A / A^2 as an abelian group -/

inductive H1Rel (A : RawRng) : A.car → A.car → Prop
  | refl (x : A.car) : H1Rel A x x
  | symm {x y : A.car} : H1Rel A x y → H1Rel A y x
  | trans {x y z : A.car} : H1Rel A x y → H1Rel A y z → H1Rel A x z
  | add_congr {x₁ x₂ y₁ y₂ : A.car} :
      H1Rel A x₁ x₂ → H1Rel A y₁ y₂ → H1Rel A (A.add x₁ y₁) (A.add x₂ y₂)
  | neg_congr {x y : A.car} : H1Rel A x y → H1Rel A (A.neg x) (A.neg y)
  | prod_zero (a b : A.car) : H1Rel A (A.mul a b) A.zero

def barH1Grp (A : RawRng) : RawAbGrp where
  car := Quot (H1Rel A)
  zero := Quot.mk (H1Rel A) A.zero
  add := Quot.lift₂ (fun x y => Quot.mk (H1Rel A) (A.add x y))
    (fun _ _ _ h => Quot.sound (H1Rel.add_congr (H1Rel.refl _) h))
    (fun _ _ _ h => Quot.sound (H1Rel.add_congr h (H1Rel.refl _)))
  neg := Quot.lift (fun x => Quot.mk (H1Rel A) (A.neg x))
    (fun _ _ h => Quot.sound (H1Rel.neg_congr h))

def barH1Quot (A : RawRng) (x : A.car) : (barH1Grp A).car :=
  Quot.mk (H1Rel A) x

/-! ## Concrete Free Non-Unital Algebras and Dual Numbers Z[x]/(x^2) -/

def zeroRng : RawRng where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  mul _ _ := PUnit.unit

def dualRng : RawRng where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  mul _ _ := 0

inductive FreeExpr (α : Type) : Type
  | zero : FreeExpr α
  | gen : α → FreeExpr α
  | add : FreeExpr α → FreeExpr α → FreeExpr α
  | neg : FreeExpr α → FreeExpr α
  | mul : FreeExpr α → FreeExpr α → FreeExpr α

inductive FreeRel (α : Type) : FreeExpr α → FreeExpr α → Prop
  | add_assoc (x y z : FreeExpr α) : FreeRel α (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x : FreeExpr α) : FreeRel α (.add .zero x) x
  | add_neg (x : FreeExpr α) : FreeRel α (.add x (.neg x)) .zero
  | add_comm (x y : FreeExpr α) : FreeRel α (.add x y) (.add y x)
  | mul_assoc (x y z : FreeExpr α) : FreeRel α (.mul (.mul x y) z) (.mul x (.mul y z))
  | mul_add_left (x y z : FreeExpr α) : FreeRel α (.mul (.add x y) z) (.add (.mul x z) (.mul y z))
  | mul_add_right (x y z : FreeExpr α) : FreeRel α (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  | add_congr_left {x₁ x₂ : FreeExpr α} (y : FreeExpr α) :
      FreeRel α x₁ x₂ → FreeRel α (.add x₁ y) (.add x₂ y)
  | add_congr_right (x : FreeExpr α) {y₁ y₂ : FreeExpr α} :
      FreeRel α y₁ y₂ → FreeRel α (.add x y₁) (.add x y₂)
  | neg_congr {x₁ x₂ : FreeExpr α} :
      FreeRel α x₁ x₂ → FreeRel α (.neg x₁) (.neg x₂)
  | mul_congr_left {x₁ x₂ : FreeExpr α} (y : FreeExpr α) :
      FreeRel α x₁ x₂ → FreeRel α (.mul x₁ y) (.mul x₂ y)
  | mul_congr_right (x : FreeExpr α) {y₁ y₂ : FreeExpr α} :
      FreeRel α y₁ y₂ → FreeRel α (.mul x y₁) (.mul x y₂)

def freeRng (α : Type) : RawRng where
  car := Quot (FreeRel α)
  zero := Quot.mk (FreeRel α) .zero
  add := Quot.lift₂ (fun x y => Quot.mk (FreeRel α) (.add x y))
    (fun _ _ _ h => Quot.sound (FreeRel.add_congr_right _ h))
    (fun _ _ _ h => Quot.sound (FreeRel.add_congr_left _ h))
  neg := Quot.lift (fun x => Quot.mk (FreeRel α) (.neg x))
    (fun _ _ h => Quot.sound (FreeRel.neg_congr h))
  mul := Quot.lift₂ (fun x y => Quot.mk (FreeRel α) (.mul x y))
    (fun _ _ _ h => Quot.sound (FreeRel.mul_congr_right _ h))
    (fun _ _ _ h => Quot.sound (FreeRel.mul_congr_left _ h))

def freeGen {α : Type} (a : α) : (freeRng α).car :=
  Quot.mk (FreeRel α) (.gen a)

/-! ## Main Theorem Statement -/

def part1_bar_functor_and_h1_pushout : Prop :=
  (∀ (A : RawRng), IsRng A →
    (∀ (n : Nat) (x y : BarExpr A (n + 2)),
      BarEq A (n + 2) x y → BarEq A (n + 1) (barDiff A n x) (barDiff A n y)) ∧
    (∀ (n : Nat) (x : BarExpr A (n + 3)),
      BarEq A (n + 1) (barDiff A n (barDiff A (n + 1) x)) .zero)) ∧
  (∀ (A B : RawRng) (f : RngHom A B), IsRng A → IsRng B → IsRngHom f →
    (∀ (n : Nat) (x y : BarExpr A n),
      BarEq A n x y → BarEq B n (barMap f n x) (barMap f n y)) ∧
    (∀ (n : Nat) (x : BarExpr A (n + 2)),
      BarEq B (n + 1) (barDiff B n (barMap f (n + 2) x)) (barMap f (n + 1) (barDiff A n x)))) ∧
  (∀ (A : RawRng) (n : Nat) (x : BarExpr A n), barMap (rngId A) n x = x) ∧
  (∀ (A B C : RawRng) (g : RngHom B C) (f : RngHom A B) (n : Nat) (x : BarExpr A n),
    barMap (rngComp g f) n x = barMap g n (barMap f n x)) ∧
  (∀ (C A B P : RawRng) (f : RngHom C A) (g : RngHom C B) (iA : RngHom A P) (iB : RngHom B P),
    IsRng C → IsRng A → IsRng B → IsRng P →
    IsRngPushout f g iA iB →
    ∃ (hf : AbHom (barH1Grp C) (barH1Grp A))
      (hg : AbHom (barH1Grp C) (barH1Grp B))
      (hiA : AbHom (barH1Grp A) (barH1Grp P))
      (hiB : AbHom (barH1Grp B) (barH1Grp P)),
      (∀ c, hf.fn (barH1Quot C c) = barH1Quot A (f.fn c)) ∧
      (∀ c, hg.fn (barH1Quot C c) = barH1Quot B (g.fn c)) ∧
      (∀ a, hiA.fn (barH1Quot A a) = barH1Quot P (iA.fn a)) ∧
      (∀ b, hiB.fn (barH1Quot B b) = barH1Quot P (iB.fn b)) ∧
      IsAbPushout hf hg hiA hiB)

def part2_coproduct_free_product_witness : Prop :=
  IsRng zeroRng ∧
  IsRng (freeRng PUnit) ∧
  IsRng (freeRng Bool) ∧
  (∃ (f g : RngHom zeroRng (freeRng PUnit))
     (iA iB : RngHom (freeRng PUnit) (freeRng Bool)),
    iA.fn (freeGen PUnit.unit) = freeGen false ∧
    iB.fn (freeGen PUnit.unit) = freeGen true ∧
    IsRngPushout f g iA iB) ∧
  BarH2Zero zeroRng ∧
  BarH2Zero (freeRng PUnit) ∧
  BarH2Zero (freeRng Bool)

def part3_pushout_failure_non_example : Prop :=
  IsRng dualRng ∧
  (∃ (f : RngHom (freeRng PUnit) zeroRng)
     (g : RngHom (freeRng PUnit) (freeRng PUnit))
     (iA : RngHom zeroRng dualRng)
     (iB : RngHom (freeRng PUnit) dualRng),
    g.fn (freeGen PUnit.unit) =
      (freeRng PUnit).mul (freeGen PUnit.unit) (freeGen PUnit.unit) ∧
    iB.fn (freeGen PUnit.unit) = (1 : Int) ∧
    IsRngPushout f g iA iB ∧
    BarH2Zero zeroRng ∧
    BarH2Zero (freeRng PUnit) ∧
    (∃ z2 : BarExpr dualRng 2,
      IsBarCycle dualRng 0 z2 ∧ ¬ IsBarBoundary dualRng 1 z2) ∧
    (∃ z3 : BarExpr dualRng 3,
      IsBarCycle dualRng 1 z3 ∧ ¬ IsBarBoundary dualRng 2 z3 ∧
      ¬ ∃ (w : BarExpr (freeRng PUnit) 3) (c : BarExpr (freeRng PUnit) 2),
        BarEq (freeRng PUnit) 2 (barDiff (freeRng PUnit) 1 w) (barMap g 2 c) ∧
        ∃ u : BarExpr dualRng 4,
          BarEq dualRng 3 (.add (barMap iB 3 w) (.neg z3)) (barDiff dualRng 2 u)))

theorem main :
    part1_bar_functor_and_h1_pushout ∧
    part2_coproduct_free_product_witness ∧
    part3_pushout_failure_non_example := by
  sorry

end OMA.S_mo_432598
