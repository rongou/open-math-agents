import Mathlib.Logic.Basic

/-!
# MathOverflow 378897: Push forward of Chern character and index theorem

Formalization of the exterior-algebraic resolution of Leung's universal curvature
formulas on `A x X` (where `A` is the affine space of connections on a bundle `E -> X`
and `R = End(E_x)` is a possibly non-commutative associative ring):

1. Canonical bijection between bilinear pairings `beta : U -> V -> R` and alternating
   `(1,1)`-forms `omega : (U x V) -> (U x V) -> R` vanishing on `U x {0}` and `{0} x V`,
   sending `beta` to `((a1, v1), (a2, v2)) |-> beta a1 v2 - beta a2 v1`. Applied to the
   evaluation pairing `ev B v = B v`, this reconciles `F^{1,1}(B, v) = B(v)` with
   `F^{1,1}((a1, v1), (a2, v2)) = a1(v2) - a2(v1)` in the universal curvature
   `F((a1, v1), (a2, v2)) = F_A(v1, v2) + a1(v2) - a2(v1)`.
2. Exact exterior-power identity for all `k : Nat` over any associative ring `R`:
   `(F^{1,1})^{\wedge k}` is an alternating `2k`-form whose evaluation on interleaved
   vectors `(B_0, 0), (0, v_0), ..., (B_{k-1}, 0), (0, v_{k-1})` equals the
   `S_k`-antisymmetrization of the `X`-wedge product `B_{pi(0)} \wedge ... \wedge B_{pi(k-1)}`,
   and whose evaluation on grouped vectors `(B_0, 0), ..., (B_{k-1}, 0), (0, v_0), ..., (0, v_{k-1})`
   picks up the exact Koszul shuffle sign `(-1)^{k(k-1)/2}`.
3. Commutative collapse: when `R` is commutative, `(F^{1,1})^{\wedge k}` collapses to
   `k! * (B_0 \wedge ... \wedge B_{k-1})` (and `(-1)^{k(k-1)/2} * k! * (B_0 \wedge ... \wedge B_{k-1})`
   on grouped inputs), cancelling the `1/k!` in the Chern character `ch(E)`.
4. Non-commutative cyclic trace identities for `k = 1, 2, 3`: for any cyclic additive trace
   `tr : R -> M`, the `2!` collapse still holds at `k = 2` (yielding Leung's symplectic form),
   while at `k = 3` the trace splits as `3 tr(B_0 \wedge B_1 \wedge B_2) - 3 tr(B_1 \wedge B_0 \wedge B_2)`.
5. Concrete `M_2(Z)` witness at `k = 3` showing `tr((F^{1,1})^{\wedge 3}) = 3 != 6 = 3! * tr(B_0 \wedge B_1 \wedge B_2)`.
-/

namespace OMA.S_mo_378897

/-- Minimal abelian group structure (additive notation). -/
structure AbGrp (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  zero_add : ∀ x : A, add zero x = x
  add_comm : ∀ x y : A, add x y = add y x
  add_neg : ∀ x : A, add x (neg x) = zero

/-- Subtraction in an abelian group. -/
def subG {A : Type} (g : AbGrp A) (x y : A) : A :=
  g.add x (g.neg y)

/-- Natural-number scalar multiplication in an abelian group. -/
def natMulG {A : Type} (g : AbGrp A) : Nat → A → A
  | 0, _ => g.zero
  | n + 1, x => g.add x (natMulG g n x)

/-- Minimal associative unital ring structure (possibly non-commutative, e.g. `End(E_x)`). -/
structure RingData (A : Type) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  zero_add : ∀ x : A, add zero x = x
  add_comm : ∀ x y : A, add x y = add y x
  add_neg : ∀ x : A, add x (neg x) = zero
  mul_assoc : ∀ x y z : A, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : A, mul one x = x
  mul_one : ∀ x : A, mul x one = x
  left_distrib : ∀ x y z : A, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z : A, mul (add x y) z = add (mul x z) (mul y z)

/-- Subtraction in a ring. -/
def rSub {A : Type} (R : RingData A) (x y : A) : A :=
  R.add x (R.neg y)

/-- Sign multiplication `(-1)^n * x` in a ring. -/
def negPow {A : Type} (R : RingData A) (n : Nat) (x : A) : A :=
  if n % 2 = 0 then x else R.neg x

/-- Natural-number scalar multiplication in a ring. -/
def natMul {A : Type} (R : RingData A) : Nat → A → A
  | 0, _ => R.zero
  | n + 1, x => R.add x (natMul R n x)

/-- Factorial `k!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Finite sum over `Fin n` in a ring. -/
def finSum {A : Type} (R : RingData A) : {n : Nat} → (Fin n → A) → A
  | 0, _ => R.zero
  | _ + 1, f => R.add (f 0) (finSum R (fun i => f i.succ))

/-- Delete the `i`-th entry of a `(n + 1)`-tuple. -/
def removeAt {n : Nat} {α : Type} (i : Fin (n + 1)) (f : Fin (n + 1) → α) : Fin n → α :=
  fun j =>
    if h : j.1 < i.1 then
      f ⟨j.1, Nat.lt_trans h i.2⟩
    else
      f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

/-- Delete entries `a` and `b` (with `a < b`) from an `(m + 2)`-tuple, preserving relative order. -/
def remove2 {m : Nat} {α : Type} (a b : Fin (m + 2)) (hab : a.1 < b.1)
    (f : Fin (m + 2) → α) : Fin m → α :=
  removeAt ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)⟩ (removeAt b f)

/-- Swap adjacent entries `p` and `p + 1` of an `(n + 1)`-tuple. -/
def swapAdj {n : Nat} {α : Type} (p : Fin n) (f : Fin (n + 1) → α) : Fin (n + 1) → α :=
  fun i =>
    if i.1 = p.1 then f ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩
    else if i.1 = p.1 + 1 then f ⟨p.1, Nat.lt_trans p.2 (Nat.lt_succ_self n)⟩
    else f i

/-- An `n`-form is alternating if swapping any two adjacent arguments negates its value. -/
def IsAltForm {A W : Type} (R : RingData A) : {n : Nat} → ((Fin n → W) → A) → Prop
  | 0, _ => True
  | m + 1, η => ∀ (p : Fin m) (w : Fin (m + 1) → W), η (swapAdj p w) = R.neg (η w)

/-- `(1, m)`-unshuffle exterior product of a `1`-form `B : V -> A` with an `m`-form `η`. -/
def wedge1 {A V : Type} (R : RingData A) {m : Nat}
    (B : V → A) (η : (Fin m → V) → A) : (Fin (m + 1) → V) → A :=
  fun v =>
    finSum R (fun i : Fin (m + 1) =>
      negPow R i.1 (R.mul (B (v i)) (η (removeAt i v))))

/-- Iterated `X`-wedge product `B_0 \wedge ... \wedge B_{k-1}` of `k` `1`-forms. -/
def wedge1List {A V : Type} (R : RingData A) : (k : Nat) → (Fin k → V → A) → (Fin k → V) → A
  | 0, _, _ => R.one
  | k + 1, B, v => wedge1 R (B 0) (wedge1List R k (fun i => B i.succ)) v

/-- `S_k`-antisymmetrization `\sum_{\pi \in S_k} sgn(\pi) (B_{\pi(0)} \wedge ... \wedge B_{\pi(k-1)})`,
defined recursively via Laplace expansion along the first factor. -/
def antisymWedge {A V : Type} (R : RingData A) : (k : Nat) → (Fin k → V → A) → (Fin k → V) → A
  | 0, _, _ => R.one
  | k + 1, B, v =>
      finSum R (fun i : Fin (k + 1) =>
        negPow R i.1 (wedge1 R (B i) (antisymWedge R k (removeAt i B)) v))

/-- `(2, m)`-unshuffle exterior product of a `2`-form `ω` with an `m`-form `η`. -/
def wedge2 {A W : Type} (R : RingData A) {m : Nat}
    (ω : W → W → A) (η : (Fin m → W) → A) : (Fin (m + 2) → W) → A :=
  fun w =>
    finSum R (fun a : Fin (m + 2) =>
      finSum R (fun b : Fin (m + 2) =>
        if h : a.1 < b.1 then
          negPow R (a.1 + b.1 - 1) (R.mul (ω (w a) (w b)) (η (remove2 a b h w)))
        else R.zero))

/-- `k`-th exterior wedge power `ω^{\wedge k}` of a `2`-form `ω`. -/
def wedge2Pow {A W : Type} (R : RingData A) : (k : Nat) → (W → W → A) → (Fin (2 * k) → W) → A
  | 0, _, _ => R.one
  | k + 1, ω, w => wedge2 R ω (wedge2Pow R k ω) w

/-- Canonical map sending a pairing `β : U -> V -> A` to a `(1,1)`-form on `U x V`:
`((a1, v1), (a2, v2)) |-> β a1 v2 - β a2 v1`. -/
def fromPairing {A U V : Type} (R : RingData A) (β : U → V → A) : (U × V) → (U × V) → A :=
  fun x y => rSub R (β x.1 y.2) (β y.1 x.2)

/-- Predicate that a `2`-form `ω` on `U x V` is bi-additive, alternating, and pure of bidegree `(1,1)`
(vanishing on `U x {0}` and `{0} x V`). -/
def IsPure11Form {A U V : Type} (R : RingData A) (gU : AbGrp U) (gV : AbGrp V)
    (ω : (U × V) → (U × V) → A) : Prop :=
  (∀ x y : U × V, ω x y = R.neg (ω y x)) ∧
  (∀ a1 a2 : U, ∀ v1 v2 : V, ∀ y : U × V,
    ω (gU.add a1 a2, gV.add v1 v2) y = R.add (ω (a1, v1) y) (ω (a2, v2) y)) ∧
  (∀ x : U × V, ∀ a1 a2 : U, ∀ v1 v2 : V,
    ω x (gU.add a1 a2, gV.add v1 v2) = R.add (ω x (a1, v1)) (ω x (a2, v2))) ∧
  (∀ a1 a2 : U, ω (a1, gV.zero) (a2, gV.zero) = R.zero) ∧
  (∀ v1 v2 : V, ω (gU.zero, v1) (gU.zero, v2) = R.zero)

/-- Predicate that a pairing `β : U -> V -> A` is bi-additive. -/
def IsBiAdditive {A U V : Type} (R : RingData A) (gU : AbGrp U) (gV : AbGrp V)
    (β : U → V → A) : Prop :=
  (∀ a1 a2 : U, ∀ v : V, β (gU.add a1 a2) v = R.add (β a1 v) (β a2 v)) ∧
  (∀ a : U, ∀ v1 v2 : V, β a (gV.add v1 v2) = R.add (β a v1) (β a v2))

/-- The universal curvature `(1,1)`-component `F^{1,1}((a1, v1), (a2, v2)) = a1(v2) - a2(v1)`. -/
def univF11 {A V : Type} (R : RingData A) : ((V → A) × V) → ((V → A) × V) → A :=
  fromPairing R (fun B v => B v)

/-- The universal curvature `F((a1, v1), (a2, v2)) = F_A(v1, v2) + a1(v2) - a2(v1)` on `A x X`. -/
def univCurv {A V : Type} (R : RingData A) (FA : V → V → A) : ((V → A) × V) → ((V → A) × V) → A :=
  fun x y => R.add (FA x.2 y.2) (univF11 R x y)

/-- Interleaved `2k`-tuple `((B_0, 0), (0, v_0), ..., (B_{k-1}, 0), (0, v_{k-1}))` in `T(A x X)`. -/
def interleave {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin k → V → A) (v : Fin k → V) : Fin (2 * k) → ((V → A) × V) :=
  fun t =>
    if t.1 % 2 = 0 then
      (B ⟨t.1 / 2, Nat.div_lt_of_lt_mul t.2⟩, v0)
    else
      (fun _ => R.zero, v ⟨t.1 / 2, Nat.div_lt_of_lt_mul t.2⟩)

/-- Grouped `2k`-tuple `((B_0, 0), ..., (B_{k-1}, 0), (0, v_0), ..., (0, v_{k-1}))` in `T(A x X)`. -/
def grouped {A V : Type} (R : RingData A) (v0 : V) {k : Nat}
    (B : Fin k → V → A) (v : Fin k → V) : Fin (2 * k) → ((V → A) × V) :=
  fun t =>
    if h : t.1 < k then
      (B ⟨t.1, h⟩, v0)
    else
      (fun _ => R.zero, v ⟨t.1 - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (by
        have h2 : 2 * k = k + k := Nat.two_mul k
        rw [← h2]; exact t.2)⟩)

/-- A cyclic additive trace `tr : R -> M` on a possibly non-commutative ring `R`. -/
structure CyclicTrace {A M : Type} (R : RingData A) (gM : AbGrp M) where
  tr : A → M
  tr_add : ∀ x y : A, tr (R.add x y) = gM.add (tr x) (tr y)
  tr_mul_comm : ∀ x y : A, tr (R.mul x y) = tr (R.mul y x)

/-- Concrete `2 x 2` integer matrices `M_2(Z)` for the `k = 3` non-commutative witness. -/
structure Mat2Int where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

/-- Standard additive abelian group on `Int`. -/
def intAbGrp : AbGrp Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg

/-- Non-commutative matrix ring `M_2(Z)`. -/
def mat2IntRing : RingData Mat2Int where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add x y := ⟨x.a11 + y.a11, x.a12 + y.a12, x.a21 + y.a21, x.a22 + y.a22⟩
  neg x := ⟨-x.a11, -x.a12, -x.a21, -x.a22⟩
  mul x y :=
    ⟨x.a11 * y.a11 + x.a12 * y.a21, x.a11 * y.a12 + x.a12 * y.a22,
     x.a21 * y.a11 + x.a22 * y.a21, x.a21 * y.a12 + x.a22 * y.a22⟩
  add_assoc x y z := by
    cases x; cases y; cases z
    simp only [Int.add_assoc]
  zero_add x := by
    cases x
    simp only [Int.zero_add]
  add_comm x y := by
    cases x; cases y
    simp only [Int.add_comm]
  add_neg x := by
    cases x
    simp only [Int.add_right_neg]
  mul_assoc x y z := by
    cases x; cases y; cases z
    simp only [Mat2Int.mk.injEq, Int.mul_add, Int.add_mul, Int.mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  one_mul x := by
    cases x
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  mul_one x := by
    cases x
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  left_distrib x y z := by
    cases x; cases y; cases z
    simp only [Mat2Int.mk.injEq, Int.mul_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  right_distrib x y z := by
    cases x; cases y; cases z
    simp only [Mat2Int.mk.injEq, Int.add_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Standard matrix trace `tr(M) = a11 + a22` on `M_2(Z)`. -/
def mat2Trace : CyclicTrace mat2IntRing intAbGrp where
  tr m := m.a11 + m.a22
  tr_add x y := by
    cases x; cases y
    dsimp [mat2IntRing, intAbGrp]
    omega
  tr_mul_comm x y := by
    cases x with | mk a1 b1 c1 d1 =>
    cases y with | mk a2 b2 c2 d2 =>
    dsimp [mat2IntRing]
    have h1 : a1 * a2 = a2 * a1 := Int.mul_comm _ _
    have h2 : b1 * c2 = c2 * b1 := Int.mul_comm _ _
    have h3 : c1 * b2 = b2 * c1 := Int.mul_comm _ _
    have h4 : d1 * d2 = d2 * d1 := Int.mul_comm _ _
    omega

/-- Three explicit `M_2(Z)`-valued `1`-forms on `Z^3`:
`B_0(v) = v_0 E_{12}`, `B_1(v) = v_1 E_{21}`, `B_2(v) = v_2 E_{11}`. -/
def mat2Forms : Fin 3 → (Fin 3 → Int) → Mat2Int
  | ⟨0, _⟩ => fun v => ⟨0, v 0, 0, 0⟩
  | ⟨1, _⟩ => fun v => ⟨0, 0, v 1, 0⟩
  | ⟨2, _⟩ => fun v => ⟨v 2, 0, 0, 0⟩

/-- Standard basis vectors `e_0, e_1, e_2` of `Z^3`. -/
def stdBasis3 : Fin 3 → (Fin 3 → Int) :=
  fun i j => if i = j then 1 else 0

/--
Main Theorem (MathOverflow 378897 — Pushforward of Chern character and exterior powers of `F^{1,1}`):
1. **Canonical `(1,1)`-form isomorphism and universal curvature**: `fromPairing` defines a bijection
   between bi-additive pairings `β : U -> V -> R` and pure alternating `(1,1)`-forms on `U x V`,
   with inverse `ω |-> ((a, v) |-> ω (a, 0) (0, v))`. In particular, the `(1,1)`-component `univF11`
   of `univCurv` satisfies `univF11 (a1, v1) (a2, v2) = a1 v2 - a2 v1`, `univF11 (B, 0) (0, v) = B v`,
   and `univF11 (0, v) (B, 0) = - B v`.
2. **Exact exterior-power formula for all `k`**: for any associative ring `R` and any `k` `1`-forms
   `B_i : V -> R` vanishing at `v0`, `(univF11)^{\wedge k}` is an alternating `2k`-form satisfying
   `(univF11)^{\wedge k}(interleave B v) = antisymWedge k B v` and
   `(univF11)^{\wedge k}(grouped B v) = (-1)^{k(k-1)/2} antisymWedge k B v`.
3. **Commutative collapse**: if `R` is commutative, then `antisymWedge k B v = k! * (B_0 \wedge ... \wedge B_{k-1})(v)`,
   hence `(univF11)^{\wedge k}(interleave B v) = k! * (B_0 \wedge ... \wedge B_{k-1})(v)` and
   `(univF11)^{\wedge k}(grouped B v) = (-1)^{k(k-1)/2} k! * (B_0 \wedge ... \wedge B_{k-1})(v)`.
4. **Non-commutative cyclic trace identities for `k = 1, 2, 3`**: for any cyclic additive trace `tr : R -> M`,
   `tr((univF11)^{\wedge 1}(interleave B v)) = tr(B_0(v_0))`,
   `tr((univF11)^{\wedge 2}(interleave B v)) = 2 * tr((B_0 \wedge B_1)(v))`, and
   `tr((univF11)^{\wedge 3}(interleave B v)) = 3 * tr((B_0 \wedge B_1 \wedge B_2)(v)) - 3 * tr((B_1 \wedge B_0 \wedge B_2)(v))`.
5. **Non-commutative `M_2(Z)` obstruction at `k = 3`**: on `Z^3` with `mat2Forms` and `stdBasis3`,
   `mat2Trace((univF11)^{\wedge 3}(interleave)) = 3` whereas `3! * mat2Trace(B_0 \wedge B_1 \wedge B_2) = 6`.
-/
theorem main :
    -- Part 1: Canonical (1,1)-form bijection and universal curvature decomposition
    (∀ (A U V : Type) (R : RingData A) (gU : AbGrp U) (gV : AbGrp V),
      (∀ β : U → V → A, IsBiAdditive R gU gV β →
        IsPure11Form R gU gV (fromPairing R β) ∧
        (∀ a : U, ∀ v : V, fromPairing R β (a, gV.zero) (gU.zero, v) = β a v) ∧
        (∀ a : U, ∀ v : V, fromPairing R β (gU.zero, v) (a, gV.zero) = R.neg (β a v))) ∧
      (∀ ω : (U × V) → (U × V) → A, IsPure11Form R gU gV ω →
        IsBiAdditive R gU gV (fun a v => ω (a, gV.zero) (gU.zero, v)) ∧
        (∀ x y : U × V, ω x y = fromPairing R (fun a v => ω (a, gV.zero) (gU.zero, v)) x y))) ∧
    (∀ (A V : Type) (R : RingData A) (v0 : V) (FA : V → V → A)
        (a1 a2 : V → A) (v1 v2 : V),
      a1 v0 = R.zero → a2 v0 = R.zero →
      univCurv R FA (a1, v1) (a2, v2) = R.add (FA v1 v2) (rSub R (a1 v2) (a2 v1)) ∧
      univF11 R (a1, v0) (fun _ => R.zero, v2) = a1 v2 ∧
      univF11 R (fun _ => R.zero, v1) (a2, v0) = R.neg (a2 v1)) ∧
    -- Part 2: Exact exterior-power formula for all k over any associative ring R
    (∀ (A V : Type) (R : RingData A) (v0 : V) (k : Nat)
        (B : Fin k → V → A) (v : Fin k → V),
      (∀ i : Fin k, B i v0 = R.zero) →
      IsAltForm R (wedge2Pow R k (univF11 (V := V) R)) ∧
      wedge2Pow R k (univF11 R) (interleave R v0 B v) = antisymWedge R k B v ∧
      wedge2Pow R k (univF11 R) (grouped R v0 B v) =
        negPow R (k * (k - 1) / 2) (antisymWedge R k B v)) ∧
    -- Part 3: Commutative collapse to k! * (B_0 \wedge ... \wedge B_{k-1})
    (∀ (A V : Type) (R : RingData A) (v0 : V),
      (∀ x y : A, R.mul x y = R.mul y x) →
      ∀ (k : Nat) (B : Fin k → V → A) (v : Fin k → V),
        (∀ i : Fin k, B i v0 = R.zero) →
        antisymWedge R k B v = natMul R (fact k) (wedge1List R k B v) ∧
        wedge2Pow R k (univF11 R) (interleave R v0 B v) =
          natMul R (fact k) (wedge1List R k B v) ∧
        wedge2Pow R k (univF11 R) (grouped R v0 B v) =
          negPow R (k * (k - 1) / 2) (natMul R (fact k) (wedge1List R k B v))) ∧
    -- Part 4: Non-commutative cyclic trace identities for k = 1, 2, 3
    (∀ (A V M : Type) (R : RingData A) (gM : AbGrp M) (T : CyclicTrace R gM) (v0 : V),
      (∀ (B : Fin 1 → V → A) (v : Fin 1 → V), (∀ i, B i v0 = R.zero) →
        T.tr (wedge2Pow R 1 (univF11 R) (interleave R v0 B v)) =
          T.tr (wedge1List R 1 B v)) ∧
      (∀ (B : Fin 2 → V → A) (v : Fin 2 → V), (∀ i, B i v0 = R.zero) →
        T.tr (wedge2Pow R 2 (univF11 R) (interleave R v0 B v)) =
          natMulG gM 2 (T.tr (wedge1List R 2 B v))) ∧
      (∀ (B : Fin 3 → V → A) (v : Fin 3 → V), (∀ i, B i v0 = R.zero) →
        T.tr (wedge2Pow R 3 (univF11 R) (interleave R v0 B v)) =
          subG gM
            (natMulG gM 3 (T.tr (wedge1List R 3 B v)))
            (natMulG gM 3 (T.tr (wedge1List R 3 (swapAdj ⟨0, Nat.zero_lt_succ 1⟩ B) v))))) ∧
    -- Part 5: Concrete M_2(Z) obstruction at k = 3
    (mat2Trace.tr (wedge2Pow mat2IntRing 3 (univF11 mat2IntRing)
        (interleave mat2IntRing (fun _ => (0 : Int)) mat2Forms stdBasis3)) = 3 ∧
      natMulG intAbGrp (fact 3)
        (mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3)) = 6 ∧
      mat2Trace.tr (wedge2Pow mat2IntRing 3 (univF11 mat2IntRing)
        (interleave mat2IntRing (fun _ => (0 : Int)) mat2Forms stdBasis3)) ≠
      natMulG intAbGrp (fact 3)
        (mat2Trace.tr (wedge1List mat2IntRing 3 mat2Forms stdBasis3))) := by
  sorry

end OMA.S_mo_378897
