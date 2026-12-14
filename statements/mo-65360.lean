import Mathlib.Init

/-!
# Which maximal closed subgroups of Lie groups are maximal subgroups?

We formalize the structural characterization and separation of maximal closed
subgroups versus maximal abstract subgroups in topological and Lie-type groups:

1. **Topological Closure Dichotomy & Open-Subgroup Sufficiency**:
   In any topological group `G`, a maximal closed subgroup `H` is a maximal
   abstract subgroup if and only if every dense subgroup containing `H` equals
   all of `G`. In particular, every open maximal closed subgroup (such as any
   maximal closed subgroup of a Lie group containing the identity component)
   is automatically a maximal abstract subgroup. Moreover, maximal abstract
   subgroups correspond bijectively across any surjective group homomorphism
   whose kernel lies in `H`.

2. **Primitive Coset Action & 2-Transitive Criterion (Golubitsky)**:
   A proper subgroup `H` of a group `G` is a maximal abstract subgroup if and
   only if the left-translation action of `G` on `G / H` is primitive. In
   particular, the point stabilizer of any 2-transitive group action (with
   decidable point equality) is a maximal abstract subgroup.

3. **Positive Lie-Type Class — Borel Subgroup of `SL_2(F)`**:
   Over any discrete field `F`, the upper-triangular Borel subgroup `B` of
   `SL_2(F)` is a maximal abstract subgroup (via Bruhat decomposition).

4. **Explicit Separation Witness (`Maximal Closed ⇏ Maximal Abstract`)**:
   In the rational affine topological group `Q ⋊_2 Z` (the rational core of
   the 1-dimensional affine Lie group `R ⋊_2 Z`, with Euclidean metric
   topology on `Q` and discrete topology on `Z`), the subgroup `{0} ⋊ Z` is
   a maximal closed subgroup, yet it is not a maximal abstract subgroup, as
   witnessed by the proper dense intermediate subgroup `Z[1/2] ⋊ Z`.
-/

namespace OMA.S_mo_65360

/-- Minimal algebraic group structure on a carrier type `α`. -/
structure GroupData (α : Type) where
  one : α
  mul : α → α → α
  inv : α → α
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one

/-- Subgroup predicate for `GroupData`. -/
def IsSubgroup {α : Type} (G : GroupData α) (H : α → Prop) : Prop :=
  H G.one ∧
  (∀ x y, H x → H y → H (G.mul x y)) ∧
  (∀ x, H x → H (G.inv x))

/-- A proper subgroup `H` is maximal (abstract) if every strictly larger
subgroup equals all of `G`. -/
def IsMaximalSubgroup {α : Type} (G : GroupData α) (H : α → Prop) : Prop :=
  IsSubgroup G H ∧
  (∃ x, ¬ H x) ∧
  (∀ K, IsSubgroup G K → (∀ x, H x → K x) → (∃ x, K x ∧ ¬ H x) → ∀ x, K x)

/-- Topological group structure on `α`: a group equipped with a topology making
multiplication and inversion continuous. -/
structure TopGroupData (α : Type) extends GroupData α where
  IsOpen : (α → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (α → Prop) → Prop),
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)
  continuous_mul : ∀ U, IsOpen U → ∀ x y, U (mul x y) →
    ∃ Vx Vy, IsOpen Vx ∧ IsOpen Vy ∧ Vx x ∧ Vy y ∧
      ∀ x' y', Vx x' → Vy y' → U (mul x' y')
  continuous_inv : ∀ U, IsOpen U → IsOpen (fun x => U (inv x))

/-- Topological closure of a subset `A` in `G`. -/
def Closure {α : Type} (G : TopGroupData α) (A : α → Prop) (x : α) : Prop :=
  ∀ U, G.IsOpen U → U x → ∃ y, U y ∧ A y

/-- A subset `A` is closed if it equals its topological closure. -/
def IsClosed {α : Type} (G : TopGroupData α) (A : α → Prop) : Prop :=
  ∀ x, Closure G A x → A x

/-- A subset `A` is dense if its closure is the whole group. -/
def IsDense {α : Type} (G : TopGroupData α) (A : α → Prop) : Prop :=
  ∀ x, Closure G A x

/-- A proper closed subgroup `H` is a maximal closed subgroup if every
strictly larger closed subgroup equals all of `G`. -/
def IsMaximalClosedSubgroup {α : Type} (G : TopGroupData α) (H : α → Prop) : Prop :=
  IsSubgroup G.toGroupData H ∧
  IsClosed G H ∧
  (∃ x, ¬ H x) ∧
  (∀ K, IsSubgroup G.toGroupData K → IsClosed G K →
    (∀ x, H x → K x) → (∃ x, K x ∧ ¬ H x) → ∀ x, K x)

/-- A surjective group homomorphism `G → Q`. -/
structure SurjHom {α β : Type} (G : GroupData α) (Q : GroupData β) where
  toFun : α → β
  map_mul : ∀ x y, toFun (G.mul x y) = Q.mul (toFun x) (toFun y)
  surj : ∀ q, ∃ x, toFun x = q

/-- Left `G`-congruence coarsening the left cosets of `H`. -/
def IsCosetCongruence {α : Type} (G : GroupData α) (H : α → Prop)
    (R : α → α → Prop) : Prop :=
  (∀ x, R x x) ∧
  (∀ x y, R x y → R y x) ∧
  (∀ x y z, R x y → R y z → R x z) ∧
  (∀ g x y, R x y → R (G.mul g x) (G.mul g y)) ∧
  (∀ x h, H h → R x (G.mul x h))

/-- Primitivity of the left-translation action of `G` on `G / H`. -/
def IsPrimitiveCosetAction {α : Type} (G : GroupData α) (H : α → Prop) : Prop :=
  ∀ R, IsCosetCongruence G H R →
    (∃ x y, R x y ∧ ¬ H (G.mul (G.inv x) y)) → ∀ x y, R x y

/-- A group action of `G` on a type `X`. -/
structure GroupAction {α : Type} (G : GroupData α) (X : Type) where
  act : α → X → X
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- 2-transitivity of a group action on `X`. -/
def IsTwoTransitive {α : Type} (G : GroupData α) (X : Type) (αAct : GroupAction G X) : Prop :=
  ∀ x1 x2 y1 y2 : X, x1 ≠ x2 → y1 ≠ y2 →
    ∃ g : α, αAct.act g x1 = y1 ∧ αAct.act g x2 = y2

/-- Minimal discrete field data for `SL_2(F)`. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv_cancel : ∀ x, x ≠ zero → mul x (inv x) = one
  eq_or_ne : ∀ x y : Carrier, x = y ∨ x ≠ y

/-- Elements of `SL_2(F)` over a field `F`. -/
structure SL2 (F : FieldData) where
  a : F.Carrier
  b : F.Carrier
  c : F.Carrier
  d : F.Carrier
  det_one : F.add (F.mul a d) (F.neg (F.mul b c)) = F.one

/-- The upper-triangular Borel subgroup `B ⊂ SL_2(F)`. -/
def sl2Borel (F : FieldData) (M : SL2 F) : Prop :=
  M.c = F.zero

/-- Raw rational pairs `(num, denPred)` representing `num / (denPred + 1)`. -/
def RawQ : Type := Int × Nat

/-- Rational equivalence relation on `RawQ`. -/
def rawQEq (x y : RawQ) : Prop :=
  x.1 * ((y.2 + 1 : Nat) : Int) = y.1 * ((x.2 + 1 : Nat) : Int)

/-- Constructive rational numbers `Q` as a quotient of `RawQ`. -/
def RatQ : Type := Quot rawQEq

/-- Canonical constructor for `RatQ`. -/
def mkQ (a : Int) (d : Nat) : RatQ := Quot.mk rawQEq (a, d)

/-- Addition on `RawQ`. -/
def rawQAdd (x y : RawQ) : RawQ :=
  (x.1 * ((y.2 + 1 : Nat) : Int) + y.1 * ((x.2 + 1 : Nat) : Int),
    (x.2 + 1) * (y.2 + 1) - 1)

/-- Negation on `RawQ`. -/
def rawQNeg (x : RawQ) : RawQ := (-x.1, x.2)

/-- Scaling by `2^m` (`m : Int`) on `RawQ`. -/
def rawQScale2 (m : Int) (x : RawQ) : RawQ :=
  match m with
  | Int.ofNat k => (x.1 * ((2 ^ k : Nat) : Int), x.2)
  | Int.negSucc k => (x.1, (x.2 + 1) * 2 ^ (k + 1) - 1)

/-- Predicate `|x| < 1 / (n + 1)` on `RawQ`. -/
def rawQAbsLt (x : RawQ) (n : Nat) : Prop :=
  Int.natAbs x.1 * (n + 1) < x.2 + 1

/-- Predicate `x` is a dyadic rational `a / 2^k` in `RatQ`. -/
def IsDyadic (q : RatQ) : Prop :=
  ∃ (a : Int) (k : Nat), q = mkQ a (2 ^ k - 1)

/-- Main theorem for `mo-65360`: characterization of when maximal closed
subgroups are maximal abstract subgroups, Golubitsky's primitivity and
2-transitivity criteria, maximality of the Borel subgroup `B ⊂ SL_2(F)`,
and an explicit separation witness in the rational affine group `Q ⋊_2 Z`. -/
theorem main :
    (∀ {α : Type} (G : TopGroupData α) (H : α → Prop),
      IsMaximalClosedSubgroup G H →
        (IsMaximalSubgroup G.toGroupData H ↔
          ∀ D, IsSubgroup G.toGroupData D → (∀ x, H x → D x) →
            IsDense G D → ∀ x, D x) ∧
        (G.IsOpen H → IsMaximalSubgroup G.toGroupData H)) ∧
    (∀ {α β : Type} (G : GroupData α) (Q : GroupData β) (π : SurjHom G Q) (H : α → Prop),
      IsSubgroup G H → (∀ x, π.toFun x = Q.one → H x) →
        (IsMaximalSubgroup G H ↔
          IsMaximalSubgroup Q (fun q => ∃ x, H x ∧ π.toFun x = q))) ∧
    (∀ {α : Type} (G : GroupData α) (H : α → Prop),
      IsSubgroup G H → (∃ x, ¬ H x) →
        (IsMaximalSubgroup G H ↔ IsPrimitiveCosetAction G H)) ∧
    (∀ {α : Type} (G : GroupData α) (X : Type) (αAct : GroupAction G X),
      (∀ x y : X, x = y ∨ x ≠ y) →
      IsTwoTransitive G X αAct →
      ∀ x0 x1 : X, x0 ≠ x1 →
        IsMaximalSubgroup G (fun g => αAct.act g x0 = x0)) ∧
    (∀ (F : FieldData),
      ∃ (G : GroupData (SL2 F)),
        (G.one.a = F.one ∧ G.one.b = F.zero ∧ G.one.c = F.zero ∧ G.one.d = F.one) ∧
        (∀ M N : SL2 F,
          (G.mul M N).a = F.add (F.mul M.a N.a) (F.mul M.b N.c) ∧
          (G.mul M N).b = F.add (F.mul M.a N.b) (F.mul M.b N.d) ∧
          (G.mul M N).c = F.add (F.mul M.c N.a) (F.mul M.d N.c) ∧
          (G.mul M N).d = F.add (F.mul M.c N.b) (F.mul M.d N.d)) ∧
        IsMaximalSubgroup G (sl2Borel F)) ∧
    (∃ (G : TopGroupData (RatQ × Int)),
      G.one = (mkQ 0 0, 0) ∧
      (∀ x y : RawQ, ∀ m n : Int,
        G.mul (Quot.mk rawQEq x, m) (Quot.mk rawQEq y, n) =
          (Quot.mk rawQEq (rawQAdd x (rawQScale2 m y)), m + n)) ∧
      (∀ x : RawQ, ∀ m : Int,
        G.inv (Quot.mk rawQEq x, m) =
          (Quot.mk rawQEq (rawQNeg (rawQScale2 (-m) x)), -m)) ∧
      (∀ U : (RatQ × Int) → Prop,
        G.IsOpen U ↔
          ∀ x : RawQ, ∀ m : Int, U (Quot.mk rawQEq x, m) →
            ∃ n : Nat, ∀ y : RawQ,
              rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m)) ∧
      IsMaximalClosedSubgroup G (fun p => p.1 = mkQ 0 0) ∧
      ¬ IsMaximalSubgroup G.toGroupData (fun p => p.1 = mkQ 0 0) ∧
      IsSubgroup G.toGroupData (fun p => IsDyadic p.1) ∧
      IsDense G (fun p => IsDyadic p.1) ∧
      (∀ p : RatQ × Int, p.1 = mkQ 0 0 → IsDyadic p.1) ∧
      (∃ p : RatQ × Int, IsDyadic p.1 ∧ p.1 ≠ mkQ 0 0) ∧
      (∃ p : RatQ × Int, ¬ IsDyadic p.1)) := by
  sorry

end OMA.S_mo_65360
