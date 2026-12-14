import Mathlib.Logic.Basic

namespace OMA.S_mo_509942

/-!
# Calculation with Galois cohomology over a local field (MO-509942)

For a prime `p > 3`, let `k = F_p((t))` and `K = F_{p^2}((t))`, with anisotropic 1-dimensional
torus `U = R^1_{K/k} G_m`, `G_d = ker[U^{2n} -> U, (u_i) |-> (prod u_i)^d]` (`n >= 1`, `d in {3, 4}`),
and `G = G_d / mu_2` where `mu_2 = {+1, -1}` embeds diagonally.

Its character group `X = X^*(G)` is the quotient of
`M_n = { a : Fin (2 * n) -> Int | 2 | sum_i a_i }` by `Int * (d, ..., d)`,
with `Gamma_k` acting via `Gamma_{K/k} = Z/2Z` by multiplication by `-1`.

We formalize:
1. Basic groups, abelian groups, `G`-modules, 1-cocycles, 1-coboundaries, first cohomology
   `H^1(G, M)`, and inflation maps along quotient homomorphisms.
2. The character module `X_{n, d}` of `G = G_d / mu_2` and its short exact sequence
   `0 -> Z/dZ -> X_{n, d} -> Y_n -> 0`.
3. The explicit finite Galois groups `Gamma_{L/k} = Z/dZ rtimes_p Z/2dZ` (order `2 * d^2`,
   for `L = F_{p^{2d}}((t^{1/d}))`, the maximal abelian exponent-`d` extension of `K`)
   and `Gamma_{L_0/k} = Z/dZ rtimes_p Z/2Z` (order `2 * d`, for `L_0 = F_{p^2}((t^{1/d}))`).
4. The inflation isomorphisms `H^1(Gamma_{L_0/k}, X) ~ H^1(Gamma_{L/k}, X) ~ H^1(Gamma_k, X)`
   and the complete explicit computation of `H^1(Gamma_k, X)` for `d = 3` and `d = 4`.
-/

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- A group with explicit operations and axioms. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- An abelian group with explicit operations and axioms. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Bijectivity of an abelian group homomorphism (isomorphism predicate). -/
def IsAbIso {A B : AbGrp} (f : AbHom A B) : Prop :=
  Function.Injective f.toFun ∧ Function.Surjective f.toFun

/-- An explicit isomorphism of abelian groups. -/
structure AbIso (A B : AbGrp) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- Direct sum of two abelian groups. -/
def abProd (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc a b c := Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_zero a := Prod.ext (A.add_zero a.1) (B.add_zero a.2)
  add_comm a b := Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)
  neg_add a := Prod.ext (A.neg_add a.1) (B.neg_add a.2)

/-- `m`-fold direct sum of an abelian group. -/
def abPow (A : AbGrp) (m : Nat) : AbGrp where
  Carrier := Fin m → A.Carrier
  zero := fun _ => A.zero
  add f g := fun i => A.add (f i) (g i)
  neg f := fun i => A.neg (f i)
  add_assoc a b c := funext fun i => A.add_assoc (a i) (b i) (c i)
  zero_add a := funext fun i => A.zero_add (a i)
  add_zero a := funext fun i => A.add_zero (a i)
  add_comm a b := funext fun i => A.add_comm (a i) (b i)
  neg_add a := funext fun i => A.neg_add (a i)

/-- The additive group of integers `Z`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add := Int.add_left_neg

/-- The cyclic abelian group `Z / m Z` for `m >= 1`. -/
def zmodAbGrp (m : Nat) (hm : 1 ≤ m) : AbGrp where
  Carrier := Fin m
  zero := ⟨0, hm⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_comm a b := by
    apply Fin.ext; dsimp only; rw [Nat.add_comm]
  neg_add a := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_add_mod]
    have hlt := a.isLt
    have hsum : m - a.val + a.val = m := by omega
    rw [hsum, Nat.mod_self]

/-- Left `G`-module structure on an abelian group `M`. -/
structure GMod (G : Grp) where
  ab : AbGrp
  act : G.Carrier → ab.Carrier → ab.Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_add : ∀ g x y, act g (ab.add x y) = ab.add (act g x) (act g y)

/-- A 1-cocycle `G -> M` (`Z^1(G, M)`). -/
structure Cocycle1 (G : Grp) (M : GMod G) where
  toFun : G.Carrier → M.ab.Carrier
  cocycle : ∀ g h, toFun (G.mul g h) = M.ab.add (toFun g) (M.act g (toFun h))

/-- Two 1-cocycles are cohomologous iff their difference is a 1-coboundary. -/
def CohomRel (G : Grp) (M : GMod G) (f₁ f₂ : Cocycle1 G M) : Prop :=
  ∃ m : M.ab.Carrier, ∀ g : G.Carrier,
    M.ab.add (f₁.toFun g) (M.ab.neg (f₂.toFun g)) = M.ab.add (M.act g m) (M.ab.neg m)

/-- Pointwise sum of two 1-cocycles. -/
def cocycleAdd {G : Grp} {M : GMod G} (f₁ f₂ : Cocycle1 G M) : Cocycle1 G M where
  toFun g := M.ab.add (f₁.toFun g) (f₂.toFun g)
  cocycle g h := by
    rw [f₁.cocycle g h, f₂.cocycle g h, M.act_add]
    rw [M.ab.add_assoc, ← M.ab.add_assoc (M.act g (f₁.toFun h)) (f₂.toFun g),
        M.ab.add_comm (M.act g (f₁.toFun h)) (f₂.toFun g),
        M.ab.add_assoc (f₂.toFun g), ← M.ab.add_assoc]

/-- Zero 1-cocycle. -/
def cocycleZero (G : Grp) (M : GMod G) : Cocycle1 G M where
  toFun _ := M.ab.zero
  cocycle g _ := by
    have h0 : M.act g M.ab.zero = M.ab.zero := by
      have h := M.act_add g M.ab.zero M.ab.zero
      rw [M.ab.zero_add] at h
      have h1 := congrArg (M.ab.add (M.ab.neg (M.act g M.ab.zero))) h
      rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h1
      exact h1.symm
    rw [h0, M.ab.zero_add]

/-- Negation of a 1-cocycle. -/
def cocycleNeg {G : Grp} {M : GMod G} (f : Cocycle1 G M) : Cocycle1 G M where
  toFun g := M.ab.neg (f.toFun g)
  cocycle g h := by
    have hneg : ∀ x y, M.ab.neg (M.ab.add x y) = M.ab.add (M.ab.neg x) (M.ab.neg y) := by
      intro x y
      have h : M.ab.add (M.ab.add (M.ab.neg x) (M.ab.neg y)) (M.ab.add x y) = M.ab.zero := by
        rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg y) x y,
            M.ab.add_comm (M.ab.neg y) x, M.ab.add_assoc x,
            M.ab.neg_add, M.ab.add_zero, M.ab.neg_add]
      have h1 := congrArg (M.ab.add (M.ab.neg (M.ab.add x y))) h
      rw [M.ab.add_zero, M.ab.add_comm (M.ab.neg (M.ab.add x y)),
          M.ab.add_assoc, M.ab.add_comm (M.ab.add x y), M.ab.neg_add, M.ab.add_zero] at h1
      exact h1.symm
    have hact_neg : ∀ x, M.act g (M.ab.neg x) = M.ab.neg (M.act g x) := by
      intro x
      have h0 : M.act g M.ab.zero = M.ab.zero := by
        have h := M.act_add g M.ab.zero M.ab.zero
        rw [M.ab.zero_add] at h
        have h1 := congrArg (M.ab.add (M.ab.neg (M.act g M.ab.zero))) h
        rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h1
        exact h1.symm
      have h : M.ab.add (M.act g (M.ab.neg x)) (M.act g x) = M.ab.zero := by
        rw [← M.act_add, M.ab.neg_add, h0]
      have h1 := congrArg (M.ab.add (M.ab.neg (M.act g x))) h
      rw [M.ab.add_zero, M.ab.add_comm (M.ab.neg (M.act g x)),
          M.ab.add_assoc, M.ab.add_comm (M.act g x), M.ab.neg_add, M.ab.add_zero] at h1
      exact h1
    rw [f.cocycle g h, hneg, hact_neg]

/-- First group cohomology `H^1(G, M) = Z^1(G, M) / B^1(G, M)` as an abelian group. -/
def cohom1AbGrp (G : Grp) (M : GMod G) : AbGrp where
  Carrier := Quot (CohomRel G M)
  zero := Quot.mk _ (cocycleZero G M)
  add q₁ q₂ := Quot.lift
    (fun f₁ => Quot.lift (fun f₂ => Quot.mk _ (cocycleAdd f₁ f₂))
      (fun f₂ f₂' ⟨m, hm⟩ => Quot.sound ⟨m, fun g => by
        dsimp only [cocycleAdd]
        have hneg : ∀ x y, M.ab.neg (M.ab.add x y) = M.ab.add (M.ab.neg x) (M.ab.neg y) := by
          intro x y
          have h : M.ab.add (M.ab.add (M.ab.neg x) (M.ab.neg y)) (M.ab.add x y) = M.ab.zero := by
            rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg y) x y,
                M.ab.add_comm (M.ab.neg y) x, M.ab.add_assoc x,
                M.ab.neg_add, M.ab.add_zero, M.ab.neg_add]
          have h1 := congrArg (M.ab.add (M.ab.neg (M.ab.add x y))) h
          rw [M.ab.add_zero, M.ab.add_comm (M.ab.neg (M.ab.add x y)),
              M.ab.add_assoc, M.ab.add_comm (M.ab.add x y), M.ab.neg_add, M.ab.add_zero] at h1
          exact h1.symm
        rw [hneg, M.ab.add_assoc, ← M.ab.add_assoc (f₂.toFun g) (M.ab.neg (f₁.toFun g)),
            M.ab.add_comm (f₂.toFun g) (M.ab.neg (f₁.toFun g)),
            ← M.ab.add_assoc (f₁.toFun g), ← M.ab.add_assoc (f₁.toFun g),
            M.ab.add_comm (f₁.toFun g) (M.ab.neg (f₁.toFun g)),
            M.ab.neg_add, M.ab.zero_add]
        exact hm g⟩) q₂)
    (fun f₁ f₁' ⟨m, hm⟩ => by
      induction q₂ using Quot.ind with | _ f₂ =>
      exact Quot.sound ⟨m, fun g => by
        dsimp only [cocycleAdd]
        have hneg : ∀ x y, M.ab.neg (M.ab.add x y) = M.ab.add (M.ab.neg x) (M.ab.neg y) := by
          intro x y
          have h : M.ab.add (M.ab.add (M.ab.neg x) (M.ab.neg y)) (M.ab.add x y) = M.ab.zero := by
            rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg y) x y,
                M.ab.add_comm (M.ab.neg y) x, M.ab.add_assoc x,
                M.ab.neg_add, M.ab.add_zero, M.ab.neg_add]
          have h1 := congrArg (M.ab.add (M.ab.neg (M.ab.add x y))) h
          rw [M.ab.add_zero, M.ab.add_comm (M.ab.neg (M.ab.add x y)),
              M.ab.add_assoc, M.ab.add_comm (M.ab.add x y), M.ab.neg_add, M.ab.add_zero] at h1
          exact h1.symm
        rw [hneg, M.ab.add_assoc, ← M.ab.add_assoc (f₂.toFun g) (M.ab.neg (f₁'.toFun g)),
            M.ab.add_comm (f₂.toFun g) (M.ab.neg (f₁'.toFun g)),
            M.ab.add_assoc (M.ab.neg (f₁'.toFun g)), M.ab.add_comm (f₂.toFun g),
            M.ab.neg_add, M.ab.add_zero]
        exact hm g⟩) q₁
  neg := Quot.lift (fun f => Quot.mk _ (cocycleNeg f))
    (fun f₁ f₂ ⟨m, hm⟩ => Quot.sound ⟨M.ab.neg m, fun g => by
      dsimp only [cocycleNeg]
      have hneg_neg : ∀ x, M.ab.neg (M.ab.neg x) = x := by
        intro x
        have h := M.ab.neg_add x
        have h1 := congrArg (M.ab.add (M.ab.neg (M.ab.neg x))) h
        rw [M.ab.add_zero, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h1
        exact h1.symm
      have hneg_add : ∀ x y, M.ab.neg (M.ab.add x y) = M.ab.add (M.ab.neg x) (M.ab.neg y) := by
        intro x y
        have h : M.ab.add (M.ab.add (M.ab.neg x) (M.ab.neg y)) (M.ab.add x y) = M.ab.zero := by
          rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg y) x y,
              M.ab.add_comm (M.ab.neg y) x, M.ab.add_assoc x,
              M.ab.neg_add, M.ab.add_zero, M.ab.neg_add]
        have h1 := congrArg (M.ab.add (M.ab.neg (M.ab.add x y))) h
        rw [M.ab.add_zero, M.ab.add_comm (M.ab.neg (M.ab.add x y)),
            M.ab.add_assoc, M.ab.add_comm (M.ab.add x y), M.ab.neg_add, M.ab.add_zero] at h1
        exact h1.symm
      have hact_neg : M.act g (M.ab.neg m) = M.ab.neg (M.act g m) := by
        have h0 : M.act g M.ab.zero = M.ab.zero := by
          have h := M.act_add g M.ab.zero M.ab.zero
          rw [M.ab.zero_add] at h
          have h1 := congrArg (M.ab.add (M.ab.neg (M.act g M.ab.zero))) h
          rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h1
          exact h1.symm
        have h : M.ab.add (M.act g (M.ab.neg m)) (M.act g m) = M.ab.zero := by
          rw [← M.act_add, M.ab.neg_add, h0]
        have h1 := congrArg (M.ab.add (M.ab.neg (M.act g m))) h
        rw [M.ab.add_zero, M.ab.add_comm (M.ab.neg (M.act g m)),
            M.ab.add_assoc, M.ab.add_comm (M.act g m), M.ab.neg_add, M.ab.add_zero] at h1
        exact h1
      have h2 := congrArg M.ab.neg (hm g)
      rw [hneg_add, hneg_add, hneg_neg, hneg_neg] at h2
      rw [hneg_neg, hact_neg, hneg_neg]
      exact h2⟩)
  add_assoc a b c := by
    induction a using Quot.ind with | _ f₁ =>
    induction b using Quot.ind with | _ f₂ =>
    induction c using Quot.ind with | _ f₃ =>
    apply congrArg (Quot.mk _)
    cases f₁; cases f₂; cases f₃
    simp only [cocycleAdd, Cocycle1.mk.injEq]
    funext g; exact M.ab.add_assoc _ _ _
  zero_add a := by
    induction a using Quot.ind with | _ f =>
    apply congrArg (Quot.mk _)
    cases f; simp only [cocycleAdd, cocycleZero, Cocycle1.mk.injEq]
    funext g; exact M.ab.zero_add _
  add_zero a := by
    induction a using Quot.ind with | _ f =>
    apply congrArg (Quot.mk _)
    cases f; simp only [cocycleAdd, cocycleZero, Cocycle1.mk.injEq]
    funext g; exact M.ab.add_zero _
  add_comm a b := by
    induction a using Quot.ind with | _ f₁ =>
    induction b using Quot.ind with | _ f₂ =>
    apply congrArg (Quot.mk _)
    cases f₁; cases f₂; simp only [cocycleAdd, Cocycle1.mk.injEq]
    funext g; exact M.ab.add_comm _ _
  neg_add a := by
    induction a using Quot.ind with | _ f =>
    apply congrArg (Quot.mk _)
    cases f; simp only [cocycleAdd, cocycleNeg, cocycleZero, Cocycle1.mk.injEq]
    funext g; exact M.ab.neg_add _

/-- Pullback of a `Q`-module along a group homomorphism `pi : G -> Q`. -/
def pullbackMod {G Q : Grp} (pi : GrpHom G Q) (M : GMod Q) : GMod G where
  ab := M.ab
  act g x := M.act (pi.toFun g) x
  act_one x := by
    have h1 : pi.toFun G.one = Q.one := by
      have h := pi.map_mul G.one G.one
      rw [G.one_mul] at h
      have h2 := congrArg (Q.mul (Q.inv (pi.toFun G.one))) h
      rw [Q.inv_mul, ← Q.mul_assoc, Q.inv_mul, Q.one_mul] at h2
      exact h2.symm
    rw [h1, M.act_one]
  act_mul g h x := by rw [pi.map_mul, M.act_mul]
  act_add g x y := M.act_add (pi.toFun g) x y

/-- Inflation map `H^1(Q, M) -> H^1(G, pi^* M)` induced by `pi : G -> Q`. -/
def inflationHom {G Q : Grp} (pi : GrpHom G Q) (M : GMod Q) :
    AbHom (cohom1AbGrp Q M) (cohom1AbGrp G (pullbackMod pi M)) where
  toFun := Quot.lift
    (fun f => Quot.mk _ {
      toFun := fun g => f.toFun (pi.toFun g)
      cocycle := fun g h => by
        change f.toFun (pi.toFun (G.mul g h)) = M.ab.add (f.toFun (pi.toFun g)) (M.act (pi.toFun g) (f.toFun (pi.toFun h)))
        rw [pi.map_mul, f.cocycle]
    })
    (fun f₁ f₂ ⟨m, hm⟩ => Quot.sound ⟨m, fun g => hm (pi.toFun g)⟩)
  map_add a b := by
    induction a using Quot.ind with | _ f₁ =>
    induction b using Quot.ind with | _ f₂ =>
    rfl

/-! ## The Character Group `X = X^*(G)` of `G = G_d / mu_2` -/

/-- Sum of an integer tuple `Fin m -> Int`. -/
def finIntSum : ∀ {m : Nat}, (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finIntSum (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨_, Nat.lt_succ_self _⟩

/-- Elements of `Z^{2n}` with even coordinate sum (characters of `U^{2n}` trivial on diagonal `mu_2`). -/
def EvenSumTuple (n : Nat) : Type :=
  { a : Fin (2 * n) → Int // 2 ∣ finIntSum a }

/-- Relation identifying tuples in `EvenSumTuple n` differing by an integer multiple of `(d, ..., d)`. -/
def CharModRel (n d : Nat) (a b : EvenSumTuple n) : Prop :=
  ∃ k : Int, ∀ i : Fin (2 * n), a.1 i - b.1 i = k * (d : Int)

/-- The character abelian group `X = X^*(G)` for `G = G_d / mu_2`. -/
def charAbGrp (n d : Nat) : AbGrp where
  Carrier := Quot (CharModRel n d)
  zero := Quot.mk _ ⟨fun _ => 0, by
    have hzero : ∀ m : Nat, finIntSum (fun _ : Fin m => (0 : Int)) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => dsimp only [finIntSum]; rw [ih]; rfl
    rw [hzero]; exact ⟨0, rfl⟩⟩
  add q₁ q₂ := Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk _ ⟨fun i => a.1 i + b.1 i, by
        have hadd : ∀ m : Nat, ∀ f g : Fin m → Int,
            finIntSum (fun i => f i + g i) = finIntSum f + finIntSum g := by
          intro m; induction m with
          | zero => intro _ _; rfl
          | succ k ih =>
            intro f g; dsimp only [finIntSum]
            rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                   (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
            omega
        rw [hadd]
        rcases a.2 with ⟨ka, hka⟩; rcases b.2 with ⟨kb, hkb⟩
        exact ⟨ka + kb, by omega⟩⟩)
      (fun b₁ b₂ ⟨k, hk⟩ => Quot.sound ⟨k, fun i => by dsimp only; have := hk i; omega⟩) q₂)
    (fun a₁ a₂ ⟨k, hk⟩ => by
      induction q₂ using Quot.ind with | _ b =>
      exact Quot.sound ⟨k, fun i => by dsimp only; have := hk i; omega⟩) q₁
  neg := Quot.lift
    (fun a => Quot.mk _ ⟨fun i => -a.1 i, by
      have hneg : ∀ m : Nat, ∀ f : Fin m → Int,
          finIntSum (fun i => -f i) = -finIntSum f := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ k ih =>
          intro f; dsimp only [finIntSum]
          rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
          omega
      rw [hneg]
      rcases a.2 with ⟨ka, hka⟩
      exact ⟨-ka, by omega⟩⟩)
    (fun a₁ a₂ ⟨k, hk⟩ => Quot.sound ⟨-k, fun i => by
      dsimp only; have := hk i
      rw [Int.neg_mul]; omega⟩)
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply congrArg (Quot.mk _); apply Subtype.ext; funext i; exact Int.add_assoc _ _ _
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _); apply Subtype.ext; funext i; exact Int.zero_add _
  add_zero a := by
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _); apply Subtype.ext; funext i; exact Int.add_zero _
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply congrArg (Quot.mk _); apply Subtype.ext; funext i; exact Int.add_comm _ _
  neg_add a := by
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _); apply Subtype.ext; funext i; exact Int.add_left_neg _

/-- The cyclic group `Z/2Z` as a `Grp` (modeling `Gal(K/k)`). -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- Given a quadratic character `eps : G -> Z/2Z`, equip any abelian group `A` with the
    `-1`-sign action of `G` (trivial on `ker eps`, negation outside `ker eps`). -/
def signMod {G : Grp} (eps : GrpHom G z2Grp) (A : AbGrp) : GMod G where
  ab := A
  act g x := match eps.toFun g with | true => A.neg x | false => x
  act_one x := by
    have h1 : eps.toFun G.one = false := by
      have h := eps.map_mul G.one G.one
      rw [G.one_mul] at h
      cases hval : eps.toFun G.one <;> simp [hval, z2Grp] at h ⊢
    rw [h1]
  act_mul g h x := by
    have hneg_neg : ∀ y, A.neg (A.neg y) = y := by
      intro y
      have h0 := A.neg_add y
      have h1 := congrArg (A.add (A.neg (A.neg y))) h0
      rw [A.add_zero, ← A.add_assoc, A.neg_add, A.zero_add] at h1
      exact h1.symm
    rw [eps.map_mul]
    cases eps.toFun g <;> cases eps.toFun h
    · rfl
    · rfl
    · rfl
    · exact (hneg_neg x).symm
  act_add g x y := by
    have hneg_add : ∀ u v, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
      intro u v
      have h : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg v) u v,
            A.add_comm (A.neg v) u, A.add_assoc u,
            A.neg_add, A.add_zero, A.neg_add]
      have h1 := congrArg (A.add (A.neg (A.add u v))) h
      rw [A.add_zero, A.add_comm (A.neg (A.add u v)),
          A.add_assoc, A.add_comm (A.add u v), A.neg_add, A.add_zero] at h1
      exact h1.symm
    cases eps.toFun g
    · rfl
    · exact hneg_add x y

/-! ## Explicit Finite Galois Groups `Gamma_{L/k}` and `Gamma_{L_0/k}` -/

/-- Action factor `p^(b mod 2)` used in the semidirect products `Z/dZ rtimes_p Z/2dZ` and `Z/dZ rtimes_p Z/2Z`. -/
def frobFactor (p : Nat) (b : Nat) : Nat :=
  if b % 2 = 0 then 1 else p

/-- The finite Galois group `Gamma_{L/k} = Gal(F_{p^{2d}}((t^{1/d})) / F_p((t))) = Z/dZ rtimes_p Z/2dZ`
    of order `2 * d^2`, for `d >= 1` and `p >= 1` with `d | (p^2 - 1)`. -/
def gammaLkGrp (p d : Nat) (hd : 1 ≤ d) (hp1 : 1 ≤ p) (hp : d ∣ p * p - 1) : Grp where
  Carrier := Fin d × Fin (2 * d)
  one := (⟨0, hd⟩, ⟨0, by omega⟩)
  mul x y :=
    (⟨(x.1.val + frobFactor p x.2.val * y.1.val) % d, Nat.mod_lt _ hd⟩,
     ⟨(x.2.val + y.2.val) % (2 * d), Nat.mod_lt _ (by omega)⟩)
  inv x :=
    (⟨(d - (frobFactor p x.2.val * x.1.val) % d) % d, Nat.mod_lt _ hd⟩,
     ⟨(2 * d - x.2.val % (2 * d)) % (2 * d), Nat.mod_lt _ (by omega)⟩)
  mul_assoc a b c := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      have hpar : (a.2.val + b.2.val) % (2 * d) % 2 = (a.2.val + b.2.val) % 2 := by
        have h2 : 2 ∣ 2 * d := ⟨d, rfl⟩
        exact Nat.mod_mod_of_dvd _ h2
      have hf : frobFactor p ((a.2.val + b.2.val) % (2 * d)) = frobFactor p (a.2.val + b.2.val) := by
        unfold frobFactor; rw [hpar]
      rw [Nat.mod_add_mod, hf]
      have frobFactor_mul_mod : ∀ b₁ b₂ : Nat,
          (frobFactor p b₁ * frobFactor p b₂) % d = frobFactor p (b₁ + b₂) % d := by
        intro b₁ b₂
        have hpp : p * p % d = 1 % d := by
          rcases hp with ⟨k, hk⟩
          have h1 : p * p = 1 + d * k := by
            have : 1 ≤ p * p := Nat.mul_pos hp1 hp1
            omega
          rw [h1, Nat.add_mul_mod_self_left]
        unfold frobFactor
        by_cases h1 : b₁ % 2 = 0 <;> by_cases h2 : b₂ % 2 = 0
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_pos h1, if_pos h2, if_pos h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_pos h1, if_neg h2, if_neg h12, Nat.one_mul]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_neg h1, if_pos h2, if_neg h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_neg h1, if_neg h2, if_pos h12, hpp]
      have hm := frobFactor_mul_mod a.2.val b.2.val
      calc (a.1.val + frobFactor p a.2.val * b.1.val + frobFactor p (a.2.val + b.2.val) * c.1.val) % d
          = (a.1.val + frobFactor p a.2.val * b.1.val +
              (frobFactor p (a.2.val + b.2.val) % d) * c.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (a.1.val + frobFactor p a.2.val * b.1.val +
              (frobFactor p a.2.val * frobFactor p b.2.val % d) * c.1.val) % d := by rw [← hm]
        _ = (a.1.val + frobFactor p a.2.val * b.1.val +
              frobFactor p a.2.val * frobFactor p b.2.val * c.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (a.1.val + frobFactor p a.2.val * (b.1.val + frobFactor p b.2.val * c.1.val)) % d := by
            rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        _ = (a.1.val + frobFactor p a.2.val * ((b.1.val + frobFactor p b.2.val * c.1.val) % d)) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only [frobFactor]
      rw [if_pos rfl, Nat.one_mul, Nat.zero_add, Nat.mod_eq_of_lt a.1.isLt]
    · apply Fin.ext; dsimp only
      rw [Nat.zero_add, Nat.mod_eq_of_lt a.2.isLt]
  mul_one a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt a.1.isLt]
    · apply Fin.ext; dsimp only
      rw [Nat.add_zero, Nat.mod_eq_of_lt a.2.isLt]
  inv_mul a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      have hpar : (2 * d - a.2.val % (2 * d)) % (2 * d) % 2 = a.2.val % 2 := by
        have hlt := a.2.isLt
        rw [Nat.mod_eq_of_lt hlt]
        have h2 : 2 ∣ 2 * d := ⟨d, rfl⟩
        rw [Nat.mod_mod_of_dvd _ h2]; omega
      have hf : frobFactor p ((2 * d - a.2.val % (2 * d)) % (2 * d)) = frobFactor p a.2.val := by
        unfold frobFactor; rw [hpar]
      rw [hf, Nat.mod_add_mod]
      have hlt : (frobFactor p a.2.val * a.1.val) % d < d := Nat.mod_lt _ hd
      calc (d - (frobFactor p a.2.val * a.1.val) % d + frobFactor p a.2.val * a.1.val) % d
          = (d - (frobFactor p a.2.val * a.1.val) % d + (frobFactor p a.2.val * a.1.val) % d) % d := by
            simp only [Nat.add_mod, Nat.mod_mod]
        _ = d % d := by congr 1; omega
        _ = 0 := Nat.mod_self d
    · apply Fin.ext; dsimp only
      have hlt := a.2.isLt
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod]
      have hsum : 2 * d - a.2.val + a.2.val = 2 * d := by omega
      rw [hsum, Nat.mod_self]
  mul_inv a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      have frobFactor_mul_mod : ∀ b₁ b₂ : Nat,
          (frobFactor p b₁ * frobFactor p b₂) % d = frobFactor p (b₁ + b₂) % d := by
        intro b₁ b₂
        have hpp : p * p % d = 1 % d := by
          rcases hp with ⟨k, hk⟩
          have h1 : p * p = 1 + d * k := by
            have : 1 ≤ p * p := Nat.mul_pos hp1 hp1
            omega
          rw [h1, Nat.add_mul_mod_self_left]
        unfold frobFactor
        by_cases h1 : b₁ % 2 = 0 <;> by_cases h2 : b₂ % 2 = 0
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_pos h1, if_pos h2, if_pos h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_pos h1, if_neg h2, if_neg h12, Nat.one_mul]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_neg h1, if_pos h2, if_neg h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_neg h1, if_neg h2, if_pos h12, hpp]
      have hm := frobFactor_mul_mod a.2.val a.2.val
      have h2a : frobFactor p (a.2.val + a.2.val) = 1 := by
        unfold frobFactor; rw [if_pos (by omega)]
      rw [h2a] at hm
      have hlt : (frobFactor p a.2.val * a.1.val) % d < d := Nat.mod_lt _ hd
      have h1 : (a.1.val + frobFactor p a.2.val * ((d - (frobFactor p a.2.val * a.1.val) % d) % d)) % d =
          (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d := by
        rw [Nat.add_mod, Nat.mul_mod (frobFactor p a.2.val) ((d - _) % d),
            Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d) +
          frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d =
          (a.1.val + frobFactor p a.2.val * d) % d := by
        rw [Nat.add_assoc, ← Nat.mul_add]
        have hsum : d - (frobFactor p a.2.val * a.1.val) % d + (frobFactor p a.2.val * a.1.val) % d = d := by omega
        rw [hsum]
      have h3 : (frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d = a.1.val % d := by
        calc (frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d
            = (frobFactor p a.2.val * (frobFactor p a.2.val * a.1.val)) % d := by
              simp only [Nat.mul_mod, Nat.mod_mod]
          _ = ((frobFactor p a.2.val * frobFactor p a.2.val) % d * a.1.val) % d := by
              rw [← Nat.mul_assoc]; simp only [Nat.mul_mod, Nat.mod_mod]
          _ = (1 % d * a.1.val) % d := by rw [hm]
          _ = a.1.val % d := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
      have h4 : (a.1.val + frobFactor p a.2.val * d) % d = a.1.val % d :=
        Nat.add_mul_mod_self_right a.1.val (frobFactor p a.2.val) d
      rw [h4] at h2
      have h5 : ((a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d +
          a.1.val % d) % d = a.1.val % d := by
        calc ((a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d +
              a.1.val % d) % d
            = ((a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d +
              (frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d) % d := by
              rw [h3]
          _ = (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d) +
              frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d := by
              rw [Nat.mod_add_mod, Nat.add_mod_mod]
          _ = a.1.val % d := h2
      have hr : (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d < d :=
        Nat.mod_lt _ hd
      have ha : a.1.val % d < d := Nat.mod_lt _ hd
      generalize (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d = r at h5 hr ⊢
      generalize a.1.val % d = s at h5 ha
      by_cases hlt' : r + s < d
      · rw [Nat.mod_eq_of_lt hlt'] at h5; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h5; omega
    · apply Fin.ext; dsimp only
      have hlt := a.2.isLt
      rw [Nat.mod_eq_of_lt hlt, Nat.add_mod_mod]
      have hsum : a.2.val + (2 * d - a.2.val) = 2 * d := by omega
      rw [hsum, Nat.mod_self]

/-- The smaller finite Galois group `Gamma_{L_0/k} = Gal(F_{p^2}((t^{1/d})) / F_p((t))) = Z/dZ rtimes_p Z/2Z`
    of order `2 * d`, for `d >= 1` and `p >= 1` with `d | (p^2 - 1)`. -/
def gammaL0kGrp (p d : Nat) (hd : 1 ≤ d) (hp1 : 1 ≤ p) (hp : d ∣ p * p - 1) : Grp where
  Carrier := Fin d × Fin 2
  one := (⟨0, hd⟩, ⟨0, by omega⟩)
  mul x y :=
    (⟨(x.1.val + frobFactor p x.2.val * y.1.val) % d, Nat.mod_lt _ hd⟩,
     ⟨(x.2.val + y.2.val) % 2, Nat.mod_lt _ (by omega)⟩)
  inv x :=
    (⟨(d - (frobFactor p x.2.val * x.1.val) % d) % d, Nat.mod_lt _ hd⟩, x.2)
  mul_assoc a b c := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      have hf : frobFactor p ((a.2.val + b.2.val) % 2) = frobFactor p (a.2.val + b.2.val) := by
        unfold frobFactor; rw [Nat.mod_mod]
      rw [Nat.mod_add_mod, hf]
      have frobFactor_mul_mod : ∀ b₁ b₂ : Nat,
          (frobFactor p b₁ * frobFactor p b₂) % d = frobFactor p (b₁ + b₂) % d := by
        intro b₁ b₂
        have hpp : p * p % d = 1 % d := by
          rcases hp with ⟨k, hk⟩
          have h1 : p * p = 1 + d * k := by
            have : 1 ≤ p * p := Nat.mul_pos hp1 hp1
            omega
          rw [h1, Nat.add_mul_mod_self_left]
        unfold frobFactor
        by_cases h1 : b₁ % 2 = 0 <;> by_cases h2 : b₂ % 2 = 0
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_pos h1, if_pos h2, if_pos h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_pos h1, if_neg h2, if_neg h12, Nat.one_mul]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_neg h1, if_pos h2, if_neg h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_neg h1, if_neg h2, if_pos h12, hpp]
      have hm := frobFactor_mul_mod a.2.val b.2.val
      calc (a.1.val + frobFactor p a.2.val * b.1.val + frobFactor p (a.2.val + b.2.val) * c.1.val) % d
          = (a.1.val + frobFactor p a.2.val * b.1.val +
              (frobFactor p (a.2.val + b.2.val) % d) * c.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (a.1.val + frobFactor p a.2.val * b.1.val +
              (frobFactor p a.2.val * frobFactor p b.2.val % d) * c.1.val) % d := by rw [← hm]
        _ = (a.1.val + frobFactor p a.2.val * b.1.val +
              frobFactor p a.2.val * frobFactor p b.2.val * c.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (a.1.val + frobFactor p a.2.val * (b.1.val + frobFactor p b.2.val * c.1.val)) % d := by
            rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        _ = (a.1.val + frobFactor p a.2.val * ((b.1.val + frobFactor p b.2.val * c.1.val) % d)) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only [frobFactor]
      rw [if_pos rfl, Nat.one_mul, Nat.zero_add, Nat.mod_eq_of_lt a.1.isLt]
    · apply Fin.ext; dsimp only
      rw [Nat.zero_add, Nat.mod_eq_of_lt a.2.isLt]
  mul_one a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt a.1.isLt]
    · apply Fin.ext; dsimp only
      rw [Nat.add_zero, Nat.mod_eq_of_lt a.2.isLt]
  inv_mul a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod]
      have hlt : (frobFactor p a.2.val * a.1.val) % d < d := Nat.mod_lt _ hd
      calc (d - (frobFactor p a.2.val * a.1.val) % d + frobFactor p a.2.val * a.1.val) % d
          = (d - (frobFactor p a.2.val * a.1.val) % d + (frobFactor p a.2.val * a.1.val) % d) % d := by
            simp only [Nat.add_mod, Nat.mod_mod]
        _ = d % d := by congr 1; omega
        _ = 0 := Nat.mod_self d
    · apply Fin.ext; dsimp only; omega
  mul_inv a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only
      have frobFactor_mul_mod : ∀ b₁ b₂ : Nat,
          (frobFactor p b₁ * frobFactor p b₂) % d = frobFactor p (b₁ + b₂) % d := by
        intro b₁ b₂
        have hpp : p * p % d = 1 % d := by
          rcases hp with ⟨k, hk⟩
          have h1 : p * p = 1 + d * k := by
            have : 1 ≤ p * p := Nat.mul_pos hp1 hp1
            omega
          rw [h1, Nat.add_mul_mod_self_left]
        unfold frobFactor
        by_cases h1 : b₁ % 2 = 0 <;> by_cases h2 : b₂ % 2 = 0
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_pos h1, if_pos h2, if_pos h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_pos h1, if_neg h2, if_neg h12, Nat.one_mul]
        · have h12 : (b₁ + b₂) % 2 ≠ 0 := by omega
          rw [if_neg h1, if_pos h2, if_neg h12, Nat.mul_one]
        · have h12 : (b₁ + b₂) % 2 = 0 := by omega
          rw [if_neg h1, if_neg h2, if_pos h12, hpp]
      have hm := frobFactor_mul_mod a.2.val a.2.val
      have h2a : frobFactor p (a.2.val + a.2.val) = 1 := by
        unfold frobFactor; rw [if_pos (by omega)]
      rw [h2a] at hm
      have hlt : (frobFactor p a.2.val * a.1.val) % d < d := Nat.mod_lt _ hd
      have h1 : (a.1.val + frobFactor p a.2.val * ((d - (frobFactor p a.2.val * a.1.val) % d) % d)) % d =
          (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d := by
        rw [Nat.add_mod, Nat.mul_mod (frobFactor p a.2.val) ((d - _) % d),
            Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d) +
          frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d =
          (a.1.val + frobFactor p a.2.val * d) % d := by
        rw [Nat.add_assoc, ← Nat.mul_add]
        have hsum : d - (frobFactor p a.2.val * a.1.val) % d + (frobFactor p a.2.val * a.1.val) % d = d := by omega
        rw [hsum]
      have h3 : (frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d = a.1.val % d := by
        calc (frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d
            = (frobFactor p a.2.val * (frobFactor p a.2.val * a.1.val)) % d := by
              simp only [Nat.mul_mod, Nat.mod_mod]
          _ = ((frobFactor p a.2.val * frobFactor p a.2.val) % d * a.1.val) % d := by
              rw [← Nat.mul_assoc]; simp only [Nat.mul_mod, Nat.mod_mod]
          _ = (1 % d * a.1.val) % d := by rw [hm]
          _ = a.1.val % d := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
      have h4 : (a.1.val + frobFactor p a.2.val * d) % d = a.1.val % d :=
        Nat.add_mul_mod_self_right a.1.val (frobFactor p a.2.val) d
      rw [h4] at h2
      have h5 : ((a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d +
          a.1.val % d) % d = a.1.val % d := by
        calc ((a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d +
              a.1.val % d) % d
            = ((a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d +
              (frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d) % d := by
              rw [h3]
          _ = (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d) +
              frobFactor p a.2.val * ((frobFactor p a.2.val * a.1.val) % d)) % d := by
              rw [Nat.mod_add_mod, Nat.add_mod_mod]
          _ = a.1.val % d := h2
      have hr : (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d < d :=
        Nat.mod_lt _ hd
      have ha : a.1.val % d < d := Nat.mod_lt _ hd
      generalize (a.1.val + frobFactor p a.2.val * (d - (frobFactor p a.2.val * a.1.val) % d)) % d = r at h5 hr ⊢
      generalize a.1.val % d = s at h5 ha
      by_cases hlt' : r + s < d
      · rw [Nat.mod_eq_of_lt hlt'] at h5; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h5; omega
    · apply Fin.ext; dsimp only; omega

/-- Canonical quotient homomorphism `Gamma_{L/k} -> Gamma_{L_0/k}`. -/
def projLToL0 (p d : Nat) (hd : 1 ≤ d) (hp1 : 1 ≤ p) (hp : d ∣ p * p - 1) :
    GrpHom (gammaLkGrp p d hd hp1 hp) (gammaL0kGrp p d hd hp1 hp) where
  toFun x := (x.1, ⟨x.2.val % 2, Nat.mod_lt _ (by omega)⟩)
  map_mul a b := by
    apply Prod.ext
    · apply Fin.ext; dsimp only [gammaLkGrp, gammaL0kGrp, frobFactor]
      rw [Nat.mod_mod]
    · apply Fin.ext; dsimp only [gammaLkGrp, gammaL0kGrp]
      have h2 : 2 ∣ 2 * d := ⟨d, rfl⟩
      rw [Nat.mod_mod_of_dvd _ h2, Nat.add_mod]

/-- The quadratic character `Gamma_{L_0/k} -> Z/2Z` (projection to `Gal(K/k)`). -/
def epsL0 (p d : Nat) (hd : 1 ≤ d) (hp1 : 1 ≤ p) (hp : d ∣ p * p - 1) :
    GrpHom (gammaL0kGrp p d hd hp1 hp) z2Grp where
  toFun x := decide (x.2.val = 1)
  map_mul a b := by
    dsimp only [gammaL0kGrp, z2Grp]
    have ha : a.2.val = 0 ∨ a.2.val = 1 := by omega
    have hb : b.2.val = 0 ∨ b.2.val = 1 := by omega
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> simp [*]

/-- Composition of group homomorphisms. -/
def grpHomComp {G H K : Grp} (g : GrpHom H K) (f : GrpHom G H) : GrpHom G K where
  toFun x := g.toFun (f.toFun x)
  map_mul a b := by rw [f.map_mul, g.map_mul]

/-- The quadratic character `Gamma_{L/k} -> Z/2Z` (projection to `Gal(K/k)`). -/
def epsL (p d : Nat) (hd : 1 ≤ d) (hp1 : 1 ≤ p) (hp : d ∣ p * p - 1) :
    GrpHom (gammaLkGrp p d hd hp1 hp) z2Grp :=
  grpHomComp (epsL0 p d hd hp1 hp) (projLToL0 p d hd hp1 hp)

/-- Subgroup predicate for the kernel of a group homomorphism. -/
def InKer {G H : Grp} (f : GrpHom G H) (g : G.Carrier) : Prop :=
  f.toFun g = H.one

/-- Kernel of a group homomorphism as a `Grp`. -/
def kerGrp {G H : Grp} (f : GrpHom G H) : Grp where
  Carrier := { g : G.Carrier // InKer f g }
  one := ⟨G.one, by
    change f.toFun G.one = H.one
    have h := f.map_mul G.one G.one
    rw [G.one_mul] at h
    have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) h
    rw [H.inv_mul, ← H.mul_assoc, H.inv_mul, H.one_mul] at h2
    exact h2.symm⟩
  mul a b := ⟨G.mul a.1 b.1, by
    change f.toFun (G.mul a.1 b.1) = H.one
    rw [f.map_mul, a.2, b.2, H.one_mul]⟩
  inv a := ⟨G.inv a.1, by
    change f.toFun (G.inv a.1) = H.one
    have h := f.map_mul (G.inv a.1) a.1
    rw [G.inv_mul] at h
    have h1 : f.toFun G.one = H.one := by
      have hm := f.map_mul G.one G.one
      rw [G.one_mul] at hm
      have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) hm
      rw [H.inv_mul, ← H.mul_assoc, H.inv_mul, H.one_mul] at h2
      exact h2.symm
    rw [h1, a.2, H.mul_one] at h
    exact h.symm⟩
  mul_assoc a b c := Subtype.ext (G.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (G.one_mul a.1)
  mul_one a := Subtype.ext (G.mul_one a.1)
  inv_mul a := Subtype.ext (G.inv_mul a.1)
  mul_inv a := Subtype.ext (G.mul_inv a.1)

/-- An abelian group viewed as a `Grp`. -/
def abToGrp (A : AbGrp) : Grp where
  Carrier := A.Carrier
  one := A.zero
  mul := A.add
  inv := A.neg
  mul_assoc := A.add_assoc
  one_mul := A.zero_add
  mul_one := A.add_zero
  inv_mul := A.neg_add
  mul_inv a := by rw [A.add_comm, A.neg_add]

/-- Main theorem for MO-509942:
    For every prime `p > 3`, `n >= 1`, and `d in {3, 4}`:
    1. `d | (p^2 - 1)`, so `Gamma_{L/k} = Z/dZ rtimes_p Z/2dZ` (order `2d^2`) and
       `Gamma_{L_0/k} = Z/dZ rtimes_p Z/2Z` (order `2d`) are well-defined finite Galois groups,
       with `Gamma_{L_0/k}` abelian iff `p % d = 1`.
    2. The character group `X = X^*(G)` splits as `Z/dZ + Z^{2n-1}` as an abelian group
       (and hence as a `-1`-sign `Gamma`-module).
    3. Inflation `H^1(Gamma_{L_0/k}, X) -> H^1(Gamma_{L/k}, X)` is an isomorphism, and for any
       group `Gamma` surjecting onto `Gamma_{L/k}` via `pi` satisfying the Kummer-theoretic
       maximality property of `L/K` (every `ker(eps o pi) -> Z/dZ` vanishes on `ker pi`, and
       every `ker pi -> Z` is trivial), inflation `H^1(Gamma_{L/k}, X) -> H^1(Gamma, X)` is
       an isomorphism.
    4. Complete explicit structure of `H^1(Gamma_{L_0/k}, X) ~ H^1(Gamma_k, X)` for `d = 3` and `d = 4`. -/
theorem main :
    ∀ (p n d : Nat), IsPrime p → 3 < p → 1 ≤ n → (d = 3 ∨ d = 4) →
    ∃ (hd1 : 1 ≤ d) (hp1 : 1 ≤ p) (hdvd : d ∣ p * p - 1),
      -- (1) Structure of Gamma_{L_0/k}: abelian iff p ≡ 1 (mod d)
      ((∀ x y : (gammaL0kGrp p d hd1 hp1 hdvd).Carrier,
          (gammaL0kGrp p d hd1 hp1 hdvd).mul x y = (gammaL0kGrp p d hd1 hp1 hdvd).mul y x) ↔
        p % d = 1) ∧
      -- (2) Character group splitting X_{n, d} ≅ Z/dZ ⊕ Z^{2n-1}
      Nonempty (AbIso (charAbGrp n d) (abProd (zmodAbGrp d hd1) (abPow intAbGrp (2 * n - 1)))) ∧
      -- (3a) Inflation H^1(Gamma_{L_0/k}, X) -> H^1(Gamma_{L/k}, X) is an isomorphism
      IsAbIso (inflationHom (projLToL0 p d hd1 hp1 hdvd)
        (signMod (epsL0 p d hd1 hp1 hdvd) (charAbGrp n d))) ∧
      -- (3b) Inflation H^1(Gamma_{L/k}, X) -> H^1(Gamma, X) is an isomorphism for any profinite
      --      Galois group Gamma surjecting onto Gamma_{L/k} with Kummer-maximal L/K
      (∀ (Gamma : Grp) (pi : GrpHom Gamma (gammaLkGrp p d hd1 hp1 hdvd)),
        Function.Surjective pi.toFun →
        (∀ φ : GrpHom (kerGrp (grpHomComp (epsL p d hd1 hp1 hdvd) pi)) (abToGrp (zmodAbGrp d hd1)),
          ∀ g : Gamma.Carrier, (h : InKer pi g) →
            φ.toFun ⟨g, by
              change (epsL p d hd1 hp1 hdvd).toFun (pi.toFun g) = false
              rw [h]; rfl⟩ = ⟨0, hd1⟩) →
        (∀ ψ : GrpHom (kerGrp pi) (abToGrp intAbGrp),
          ∀ g : (kerGrp pi).Carrier, ψ.toFun g = (0 : Int)) →
        IsAbIso (inflationHom pi (signMod (epsL p d hd1 hp1 hdvd) (charAbGrp n d)))) ∧
      -- (4) Complete explicit computation of H^1(Gamma_{L_0/k}, X) ≅ H^1(Gamma_k, X)
      (d = 3 → p % 3 = 1 →
        Nonempty (AbIso
          (cohom1AbGrp (gammaL0kGrp p d hd1 hp1 hdvd) (signMod (epsL0 p d hd1 hp1 hdvd) (charAbGrp n d)))
          (abPow (zmodAbGrp 2 (by omega)) (2 * n - 1)))) ∧
      (d = 3 → p % 3 = 2 →
        Nonempty (AbIso
          (cohom1AbGrp (gammaL0kGrp p d hd1 hp1 hdvd) (signMod (epsL0 p d hd1 hp1 hdvd) (charAbGrp n d)))
          (abProd (zmodAbGrp 3 (by omega)) (abPow (zmodAbGrp 2 (by omega)) (2 * n - 1))))) ∧
      (d = 4 → p % 4 = 1 →
        Nonempty (AbIso
          (cohom1AbGrp (gammaL0kGrp p d hd1 hp1 hdvd) (signMod (epsL0 p d hd1 hp1 hdvd) (charAbGrp n d)))
          (abPow (zmodAbGrp 2 (by omega)) (2 * n + 1)))) ∧
      (d = 4 → p % 4 = 3 →
        Nonempty (AbIso
          (cohom1AbGrp (gammaL0kGrp p d hd1 hp1 hdvd) (signMod (epsL0 p d hd1 hp1 hdvd) (charAbGrp n d)))
          (abProd (zmodAbGrp 4 (by omega)) (abPow (zmodAbGrp 2 (by omega)) (2 * n))))) := by
  sorry

end OMA.S_mo_509942
