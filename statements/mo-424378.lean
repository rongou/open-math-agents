import Mathlib.Algebra.Field.Basic

/-!
# Characters of Tori in Finite Reductive Groups (MathOverflow 424378)

This file formalizes the complete answer to MathOverflow 424378 (*Characters of tori in
finite reductive group*):

> Let `G` be a connected split reductive group over a finite field `k` with connected centre.
> Let `T` be a maximal split torus with Weyl group `W`. Does every `W`-invariant character
> `θ : T(k) → A` (e.g. `A = ℂˣ`) extend to a character of `G(k)`?

The answer is **YES**, and we formalize both the general theorem and its sharp boundaries
across four pillars:

1. **General Split Reductive Group Extension Theorem (Connected Centre)**:
   For any finite field `F` of cardinality `q = p^f` (`p ≥ 2`, `f ≥ 1`), any split root
   datum `rd` with connected centre over `F` (meaning every simple root has pairing a power
   of `p` with some cocharacter in `X_*(T)`), and any split reductive group `G` realizing
   `rd` (with Bruhat factorization `G = T · G_sc`, `T ∩ G_sc = T_sc`, and Weyl lifts),
   every `W`-invariant character `θ : T(F) → A` into any abelian group `A` vanishes on the
   coroot torus `T_sc(F)` and extends to a character `χ : G → A` (which is unique whenever
   `G_sc ⊆ [G, G]`). Conversely, every character of `G` restricts to a `W`-invariant
   character of `T(F)`.
2. **Exact Necessary & Sufficient Criterion (`AllRootsCoprime`)**:
   Without assuming connected centre, every `W`-invariant character of `T(F)` extends to
   `G(F)` (vanishing on `G_sc`) whenever each simple root has a cocharacter pairing coprime
   to `q - 1`. Conversely, if a simple root has all cocharacter pairings even, `q` is odd,
   the corresponding simple coroot is isolated mod 2 in `X_*(T)`, and every character of
   `G` vanishes on `G_sc`, then there exists a `W`-invariant character `θ : T(F) → {±1}`
   that does NOT extend to `G(F)`.
3. **Concrete Counterexample `SL_2(F)` (All Odd `q ≥ 3`) & Char-2 Contrast**:
   Over every finite field `F` of odd cardinality `q ≥ 3` (where `Z(SL_2) = μ_2` is
   disconnected), the quadratic character on the diagonal torus of `SL_2(F)` is non-trivial
   and `W`-invariant, yet does NOT extend to any character of `SL_2(F)` (covering both
   `q ≥ 5` where `SL_2(F)` is perfect and `q = 3` where `-I ∈ [SL_2(F_3), SL_2(F_3)]`).
   In contrast, for every finite field `F` of even cardinality (char 2, where `Z(SL_2)` is
   connected), every `W`-invariant character of `T(F)` is trivial and extends to `SL_2(F)`.
4. **Concrete Positive Families `PGL_2(F)`, `GL_n(F)`, and `SL_n(F)` (`n ≥ 3`)**:
   - For `PGL_2(F)` over any finite field `F` (trivial connected centre), every
     `W`-invariant character of `T(F)` extends explicitly via `det`.
   - For `GL_n(F)` (`n ≥ 1`, connected centre `G_m`), every `S_n`-invariant character of
     the diagonal torus `(Fˣ)^n` factors uniquely through the product map `det` and
     extends to any group with a determinant homomorphism.
   - For `SL_n(F)` (`n ≥ 3`, disconnected centre `μ_n` yet every simple root primitive),
     every `S_n`-invariant character of the determinant-1 torus is identically trivial and
     therefore extends trivially.
-/

namespace OMA.S_mo_424378

/-! ### Constructive Finite Cardinality and Multiplicative Units -/

/-- An explicit bijection between `α` and `Fin n`, giving a constructive cardinality `n`. -/
structure FinBij (α : Type) (n : Nat) where
  toFun : α → Fin n
  invFun : Fin n → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ i, toFun (invFun i) = i

/-- Nonzero elements of a field `F`, forming the multiplicative group `Fˣ`. -/
def UnitsF (F : Type) [Field F] : Type := { x : F // x ≠ 0 }

/-- Identity element `1` in `UnitsF F`. -/
def uOne {F : Type} [Field F] : UnitsF F := ⟨1, one_ne_zero⟩

/-- Multiplication in `UnitsF F`. -/
def uMul {F : Type} [Field F] (a b : UnitsF F) : UnitsF F :=
  ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩

/-- Inverse in `UnitsF F`. -/
def uInv {F : Type} [Field F] (a : UnitsF F) : UnitsF F :=
  ⟨a.1⁻¹, inv_ne_zero a.2⟩

/-- Natural-number power in `UnitsF F`. -/
def uPowNat {F : Type} [Field F] (a : UnitsF F) : Nat → UnitsF F
  | 0 => uOne
  | n + 1 => uMul a (uPowNat a n)

/-- Integer power in `UnitsF F`. -/
def uPow {F : Type} [Field F] (a : UnitsF F) : Int → UnitsF F
  | Int.ofNat n => uPowNat a n
  | Int.negSucc n => uInv (uPowNat a (n + 1))

/-- Product of `n` elements in `UnitsF F`. -/
def prodUnits {F : Type} [Field F] : ∀ {n : Nat}, (Fin n → UnitsF F) → UnitsF F
  | 0, _ => uOne
  | n + 1, f => uMul (f ⟨0, Nat.zero_lt_succ n⟩)
      (prodUnits (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-! ### Abstract Abelian Target Group and Sign Group `{±1}` -/

/-- A multiplicative abelian group `A` serving as the target of characters (e.g. `ℂˣ`). -/
structure AbGroup (A : Type) where
  one : A
  mul : A → A → A
  inv : A → A
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_inv : ∀ a, mul a (inv a) = one
  mul_comm : ∀ a b, mul a b = mul b a

/-- The multiplicative sign group `{+1, -1}` (implemented as `Bool`: `false = +1`, `true = -1`). -/
def signAbGroup : AbGroup Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl

/-- Abstract group structure on a type `G`. -/
structure GrpStruct (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A character (group homomorphism) from a group `G` to an abelian group `A`. -/
structure GroupChar {G A : Type} (grp : GrpStruct G) (ab : AbGroup A) where
  toFun : G → A
  map_one : toFun grp.one = ab.one
  map_mul : ∀ x y, toFun (grp.mul x y) = ab.mul (toFun x) (toFun y)

/-! ### Split Root Data, Split Maximal Tori, and Split Reductive Groups -/

/-- Sum of `n` integers. -/
def sumInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ +
      sumInt (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Canonical `ℤ`-pairing `⟨χ, λ⟩ = ∑_i χ(i) · λ(i)` between `X^*(T) = ℤ^r` and `X_*(T) = ℤ^r`. -/
def pairing {r : Nat} (χ lam : Fin r → Int) : Int :=
  sumInt (fun i => χ i * lam i)

/-- A split reductive root datum of rank `r` with `nSimple` simple roots and coroots. -/
structure SplitRootDatum (r nSimple : Nat) where
  simpleRoot : Fin nSimple → (Fin r → Int)
  simpleCoroot : Fin nSimple → (Fin r → Int)
  cartan_diag : ∀ j : Fin nSimple, pairing (simpleRoot j) (simpleCoroot j) = 2

/-- `F`-points of the split maximal torus `T(F) = X_*(T) ⊗_ℤ Fˣ ≅ (Fˣ)^r`. -/
def TorusPt (F : Type) [Field F] (r : Nat) : Type := Fin r → UnitsF F

/-- Identity element of `T(F)`. -/
def tOne {F : Type} [Field F] {r : Nat} : TorusPt F r := fun _ => uOne

/-- Multiplication in `T(F)`. -/
def tMul {F : Type} [Field F] {r : Nat} (s t : TorusPt F r) : TorusPt F r :=
  fun i => uMul (s i) (t i)

/-- Evaluate a character `χ ∈ X^*(T)` on `t ∈ T(F)`. -/
def evalChar {F : Type} [Field F] {r : Nat} (χ : Fin r → Int) (t : TorusPt F r) : UnitsF F :=
  prodUnits (fun i => uPow (t i) (χ i))

/-- Evaluate a cocharacter `λ ∈ X_*(T)` on `u ∈ Fˣ`, producing an element of `T(F)`. -/
def evalCochar {F : Type} [Field F] {r : Nat} (lam : Fin r → Int) (u : UnitsF F) : TorusPt F r :=
  fun i => uPow u (lam i)

/-- Action of the `j`-th simple reflection `s_j ∈ W` on `T(F)`:
    `s_j(t) = t · α_j^∨(α_j(t)⁻¹)`. -/
def weylRefl {F : Type} [Field F] {r nSimple : Nat}
    (rd : SplitRootDatum r nSimple) (j : Fin nSimple) (t : TorusPt F r) : TorusPt F r :=
  tMul t (evalCochar (rd.simpleCoroot j) (uInv (evalChar (rd.simpleRoot j) t)))

/-- Product of `n` elements in `T(F)`. -/
def prodTorus {F : Type} [Field F] {r : Nat} :
    ∀ {n : Nat}, (Fin n → TorusPt F r) → TorusPt F r
  | 0, _ => tOne
  | n + 1, f => tMul (f ⟨0, Nat.zero_lt_succ n⟩)
      (prodTorus (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- The coroot torus `T_sc(F) = ∏_j α_j^∨(Fˣ) ⊆ T(F)` (image of the simply connected
    maximal torus `T_sc(F)` in `T(F)`). -/
def InCorootTorus {F : Type} [Field F] {r nSimple : Nat}
    (rd : SplitRootDatum r nSimple) (t : TorusPt F r) : Prop :=
  ∃ u : Fin nSimple → UnitsF F,
    t = prodTorus (fun j => evalCochar (rd.simpleCoroot j) (u j))

/-- A character `θ : T(F) → A` of the split maximal torus. -/
structure TorusChar (F : Type) [Field F] (r : Nat) {A : Type} (ab : AbGroup A) where
  toFun : TorusPt F r → A
  map_one : toFun tOne = ab.one
  map_mul : ∀ s t, toFun (tMul s t) = ab.mul (toFun s) (toFun t)

/-- `W`-invariance of a torus character `θ : T(F) → A` (checked on simple reflections,
    which generate the Weyl group `W`). -/
def IsWeylInvariant {F : Type} [Field F] {r nSimple : Nat} {A : Type} {ab : AbGroup A}
    (rd : SplitRootDatum r nSimple) (θ : TorusChar F r ab) : Prop :=
  ∀ (j : Fin nSimple) (t : TorusPt F r), θ.toFun (weylRefl rd j t) = θ.toFun t

/-- Connected centre of a split reductive group over a field of characteristic `p`:
    `Z(G) = ⋂_α ker(α)` is connected iff `X^*(T) / ℤΦ` has no prime-to-`p` torsion,
    equivalently every simple root admits a cocharacter pairing equal to a power of `p`. -/
def HasConnectedCentre {r nSimple : Nat} (rd : SplitRootDatum r nSimple) (p : Nat) : Prop :=
  ∀ j : Fin nSimple, ∃ (m : Nat) (lam : Fin r → Int),
    pairing (rd.simpleRoot j) lam = Int.ofNat (p ^ m)

/-- Sharp coprimality condition: every simple root admits a cocharacter pairing
    coprime to `q - 1`. -/
def AllRootsCoprime {r nSimple : Nat} (rd : SplitRootDatum r nSimple) (q : Nat) : Prop :=
  ∀ j : Fin nSimple, ∃ (d : Nat) (lam : Fin r → Int),
    Nat.Coprime d (q - 1) ∧ pairing (rd.simpleRoot j) lam = Int.ofNat d

/-- A connected split reductive group `G(F)` realizing the root datum `rd`,
    equipped with its maximal split torus `ιT : T(F) ↪ G(F)`, its simply connected
    derived image `Gsc ◁ G(F)` satisfying Bruhat factorization `G(F) = T(F) · Gsc`
    and `T(F) ∩ Gsc = T_sc(F)`, and Weyl lifts normalizing `T(F)`. -/
structure SplitReductiveGroup (F : Type) [Field F] (r nSimple : Nat)
    (rd : SplitRootDatum r nSimple) (G : Type) where
  grp : GrpStruct G
  ιT : TorusPt F r → G
  ιT_one : ιT tOne = grp.one
  ιT_mul : ∀ s t, ιT (tMul s t) = grp.mul (ιT s) (ιT t)
  Gsc : G → Prop
  Gsc_one : Gsc grp.one
  Gsc_mul : ∀ x y, Gsc x → Gsc y → Gsc (grp.mul x y)
  Gsc_inv : ∀ x, Gsc x → Gsc (grp.inv x)
  Gsc_normal : ∀ g s, Gsc s → Gsc (grp.mul (grp.mul g s) (grp.inv g))
  bruhat_factor : ∀ g : G, ∃ (t : TorusPt F r) (s : G), Gsc s ∧ g = grp.mul (ιT t) s
  torus_inter_Gsc : ∀ t : TorusPt F r, Gsc (ιT t) ↔ InCorootTorus rd t
  weyl_lift : ∀ j : Fin nSimple, ∃ n : G, ∀ t : TorusPt F r,
    grp.mul (grp.mul n (ιT t)) (grp.inv n) = ιT (weylRefl rd j t)

/-- A character `χ : G → A` extends a torus character `θ : T(F) → A`. -/
def Extends {F : Type} [Field F] {r nSimple : Nat} {rd : SplitRootDatum r nSimple}
    {G A : Type} {ab : AbGroup A}
    (srg : SplitReductiveGroup F r nSimple rd G)
    (θ : TorusChar F r ab) (χ : GroupChar srg.grp ab) : Prop :=
  ∀ t : TorusPt F r, χ.toFun (srg.ιT t) = θ.toFun t

/-! ### Concrete Matrix Groups `Mat2`, `SL_2(F)`, `GL_2(F)`, `PGL_2(F)` -/

/-- `2 × 2` matrices over a field `F`. -/
structure Mat2 (F : Type) where
  a : F
  b : F
  c : F
  d : F

/-- Identity `2 × 2` matrix. -/
def mat2One {F : Type} [Field F] : Mat2 F := ⟨1, 0, 0, 1⟩

/-- Multiplication of `2 × 2` matrices. -/
def mat2Mul {F : Type} [Field F] (x y : Mat2 F) : Mat2 F :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

/-- Determinant of a `2 × 2` matrix. -/
def det2 {F : Type} [Field F] (x : Mat2 F) : F := x.a * x.d - x.b * x.c

/-- `SL_2(F) = { M ∈ Mat2 F | det2 M = 1 }`. -/
def SL2 (F : Type) [Field F] : Type := { M : Mat2 F // det2 M = 1 }

/-- Multiplication in `SL_2(F)`. -/
def sl2Mul {F : Type} [Field F] (x y : SL2 F) : SL2 F :=
  ⟨mat2Mul x.1 y.1, by
    have hx := x.2
    have hy := y.2
    unfold det2 mat2Mul at *
    have h1 : (x.1.a * y.1.a) * (x.1.c * y.1.b) = (x.1.a * y.1.b) * (x.1.c * y.1.a) := by
      simp only [mul_left_comm, mul_comm]
    have h2 : (x.1.b * y.1.c) * (x.1.d * y.1.d) = (x.1.b * y.1.d) * (x.1.d * y.1.c) := by
      simp only [mul_left_comm, mul_comm]
    have h3 : (x.1.a * y.1.a) * (x.1.d * y.1.d) = (x.1.a * x.1.d) * (y.1.a * y.1.d) := by
      simp only [mul_left_comm, mul_comm]
    have h4 : (x.1.b * y.1.c) * (x.1.c * y.1.b) = (x.1.b * x.1.c) * (y.1.b * y.1.c) := by
      simp only [mul_left_comm, mul_comm]
    have h5 : (x.1.a * y.1.b) * (x.1.d * y.1.c) = (x.1.a * x.1.d) * (y.1.b * y.1.c) := by
      simp only [mul_left_comm, mul_comm]
    have h6 : (x.1.b * y.1.d) * (x.1.c * y.1.a) = (x.1.b * x.1.c) * (y.1.a * y.1.d) := by
      simp only [mul_left_comm, mul_comm]
    have hdet :
        (x.1.a * y.1.a + x.1.b * y.1.c) * (x.1.c * y.1.b + x.1.d * y.1.d) -
        (x.1.a * y.1.b + x.1.b * y.1.d) * (x.1.c * y.1.a + x.1.d * y.1.c) =
        (x.1.a * x.1.d - x.1.b * x.1.c) * (y.1.a * y.1.d - y.1.b * y.1.c) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, h1, h2, h3, h4, h5, h6]
      generalize (x.1.a * y.1.b) * (x.1.c * y.1.a) = t1
      generalize (x.1.b * y.1.d) * (x.1.d * y.1.c) = t2
      generalize (x.1.a * x.1.d) * (y.1.a * y.1.d) = t3
      generalize (x.1.b * x.1.c) * (y.1.b * y.1.c) = t4
      generalize (x.1.a * x.1.d) * (y.1.b * y.1.c) = t5
      generalize (x.1.b * x.1.c) * (y.1.a * y.1.d) = t6
      rw [sub_eq_add_neg]
      calc (t1 + t4 + (t3 + t2)) + -((t1 + t6) + (t5 + t2))
          = (t1 + t4 + (t3 + t2)) + ((-t1 + -t6) + (-t5 + -t2)) := by rw [neg_add, neg_add, neg_add]
        _ = (t1 + -t1) + (t2 + -t2) + ((t3 + -t6) + (-t5 + t4)) := by
            simp only [add_assoc, add_left_comm, add_comm]
        _ = (t3 + -t6) + (-t5 + t4) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
        _ = (t3 - t6) - (t5 - t4) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    rw [hdet, hx, hy, one_mul]⟩

/-- Identity in `SL_2(F)`. -/
def sl2One {F : Type} [Field F] : SL2 F :=
  ⟨mat2One, by unfold det2 mat2One; simp⟩

/-- Inverse in `SL_2(F)`. -/
def sl2Inv {F : Type} [Field F] (x : SL2 F) : SL2 F :=
  ⟨⟨x.1.d, -x.1.b, -x.1.c, x.1.a⟩, by
    have hx := x.2
    unfold det2 at *
    rw [mul_comm x.1.d x.1.a, neg_mul_neg]
    exact hx⟩

/-- Group structure on `SL_2(F)`. -/
def sl2Grp (F : Type) [Field F] : GrpStruct (SL2 F) where
  one := sl2One
  mul := sl2Mul
  inv := sl2Inv
  mul_assoc := fun x y z => by
    apply Subtype.ext; cases x; cases y; cases z
    simp only [sl2Mul, mat2Mul]
    congr 1 <;> (simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm])
  one_mul := fun x => by
    apply Subtype.ext; cases x
    simp only [sl2Mul, sl2One, mat2Mul, mat2One]
    congr 1 <;> simp
  mul_one := fun x => by
    apply Subtype.ext; cases x
    simp only [sl2Mul, sl2One, mat2Mul, mat2One]
    congr 1 <;> simp
  inv_mul := fun x => by
    apply Subtype.ext
    have hx := x.2; unfold det2 at hx
    simp only [sl2Mul, sl2Inv, sl2One, mat2Mul, mat2One]
    congr 1
    · rw [mul_comm x.1.d x.1.a, neg_mul, ← sub_eq_add_neg]; exact hx
    · rw [neg_mul, mul_comm x.1.d x.1.b, add_neg_cancel]
    · rw [neg_mul, mul_comm x.1.a x.1.c, neg_add_cancel]
    · rw [neg_mul, add_comm, ← sub_eq_add_neg, mul_comm x.1.c x.1.b]; exact hx
  mul_inv := fun x => by
    apply Subtype.ext
    have hx := x.2; unfold det2 at hx
    simp only [sl2Mul, sl2Inv, sl2One, mat2Mul, mat2One]
    congr 1
    · rw [mul_neg, ← sub_eq_add_neg]; exact hx
    · rw [mul_neg, mul_comm x.1.b x.1.a, neg_add_cancel]
    · rw [mul_neg, mul_comm x.1.d x.1.c, add_neg_cancel]
    · rw [mul_neg, add_comm, ← sub_eq_add_neg, mul_comm x.1.d x.1.a, mul_comm x.1.c x.1.b]; exact hx

/-- Maximal split torus embedding `t ↦ diag(t, t⁻¹)` in `SL_2(F)`. -/
def sl2Diag {F : Type} [Field F] (t : UnitsF F) : SL2 F :=
  ⟨⟨t.1, 0, 0, t.1⁻¹⟩, by unfold det2; simp [mul_inv_cancel₀ t.2]⟩

/-- `GL_2(F) = { M ∈ Mat2 F | det2 M ≠ 0 }`. -/
def GL2 (F : Type) [Field F] : Type := { M : Mat2 F // det2 M ≠ 0 }

/-- Scalar equivalence relation on `GL_2(F)` defining `PGL_2(F)`. -/
def pgl2Rel {F : Type} [Field F] (x y : GL2 F) : Prop :=
  ∃ c : UnitsF F,
    y.1.a = c.1 * x.1.a ∧ y.1.b = c.1 * x.1.b ∧
    y.1.c = c.1 * x.1.c ∧ y.1.d = c.1 * x.1.d

/-- Setoid on `GL_2(F)` modulo scalar matrices. -/
def pgl2Setoid (F : Type) [Field F] : Setoid (GL2 F) where
  r := pgl2Rel
  iseqv :=
    ⟨fun _ => ⟨uOne, by simp [uOne]⟩,
     fun ⟨c, ha, hb, hc, hd⟩ => ⟨uInv c, by
       refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [uInv, ha, hb, hc, hd, inv_mul_cancel_left₀ c.2]⟩,
     fun ⟨c1, ha1, hb1, hc1, hd1⟩ ⟨c2, ha2, hb2, hc2, hd2⟩ => ⟨uMul c2 c1, by
       refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [uMul, ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2, mul_assoc]⟩⟩

/-- `PGL_2(F) = GL_2(F) / Fˣ`. -/
def PGL2 (F : Type) [Field F] : Type := Quotient (pgl2Setoid F)

/-- Diagonal torus element `diag(t, 1)` in `GL_2(F)`. -/
def gl2Diag1 {F : Type} [Field F] (t : UnitsF F) : GL2 F :=
  ⟨⟨t.1, 0, 0, 1⟩, by unfold det2; simp [t.2]⟩

/-- Maximal split torus embedding `t ↦ [diag(t, 1)]` in `PGL_2(F)`. -/
def pgl2Diag {F : Type} [Field F] (t : UnitsF F) : PGL2 F :=
  Quotient.mk (pgl2Setoid F) (gl2Diag1 t)

/-- Multiplication in `GL_2(F)`. -/
def gl2Mul {F : Type} [Field F] (x y : GL2 F) : GL2 F :=
  ⟨mat2Mul x.1 y.1, by
    have hdet : det2 (mat2Mul x.1 y.1) = det2 x.1 * det2 y.1 := by
      unfold det2 mat2Mul
      have h1 : (x.1.a * y.1.a) * (x.1.c * y.1.b) = (x.1.a * y.1.b) * (x.1.c * y.1.a) := by
        simp only [mul_left_comm, mul_comm]
      have h2 : (x.1.b * y.1.c) * (x.1.d * y.1.d) = (x.1.b * y.1.d) * (x.1.d * y.1.c) := by
        simp only [mul_left_comm, mul_comm]
      have h3 : (x.1.a * y.1.a) * (x.1.d * y.1.d) = (x.1.a * x.1.d) * (y.1.a * y.1.d) := by
        simp only [mul_left_comm, mul_comm]
      have h4 : (x.1.b * y.1.c) * (x.1.c * y.1.b) = (x.1.b * x.1.c) * (y.1.b * y.1.c) := by
        simp only [mul_left_comm, mul_comm]
      have h5 : (x.1.a * y.1.b) * (x.1.d * y.1.c) = (x.1.a * x.1.d) * (y.1.b * y.1.c) := by
        simp only [mul_left_comm, mul_comm]
      have h6 : (x.1.b * y.1.d) * (x.1.c * y.1.a) = (x.1.b * x.1.c) * (y.1.a * y.1.d) := by
        simp only [mul_left_comm, mul_comm]
      simp only [add_mul, mul_add, sub_mul, mul_sub, h1, h2, h3, h4, h5, h6]
      generalize (x.1.a * y.1.b) * (x.1.c * y.1.a) = t1
      generalize (x.1.b * y.1.d) * (x.1.d * y.1.c) = t2
      generalize (x.1.a * x.1.d) * (y.1.a * y.1.d) = t3
      generalize (x.1.b * x.1.c) * (y.1.b * y.1.c) = t4
      generalize (x.1.a * x.1.d) * (y.1.b * y.1.c) = t5
      generalize (x.1.b * x.1.c) * (y.1.a * y.1.d) = t6
      rw [sub_eq_add_neg]
      calc (t1 + t4 + (t3 + t2)) + -((t1 + t6) + (t5 + t2))
          = (t1 + t4 + (t3 + t2)) + ((-t1 + -t6) + (-t5 + -t2)) := by rw [neg_add, neg_add, neg_add]
        _ = (t1 + -t1) + (t2 + -t2) + ((t3 + -t6) + (-t5 + t4)) := by
            simp only [add_assoc, add_left_comm, add_comm]
        _ = (t3 + -t6) + (-t5 + t4) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
        _ = (t3 - t6) - (t5 - t4) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    rw [hdet]
    exact mul_ne_zero x.2 y.2⟩

/-- Identity in `GL_2(F)`. -/
def gl2One {F : Type} [Field F] : GL2 F :=
  ⟨mat2One, by unfold det2 mat2One; simp⟩

/-- Inverse in `GL_2(F)`. -/
def gl2Inv {F : Type} [Field F] (x : GL2 F) : GL2 F :=
  let d := det2 x.1
  ⟨⟨d⁻¹ * x.1.d, -(d⁻¹ * x.1.b), -(d⁻¹ * x.1.c), d⁻¹ * x.1.a⟩, by
    have hdet : det2 ⟨d⁻¹ * x.1.d, -(d⁻¹ * x.1.b), -(d⁻¹ * x.1.c), d⁻¹ * x.1.a⟩ = d⁻¹ := by
      unfold det2
      rw [neg_mul_neg]
      have h1 : d⁻¹ * x.1.d * (d⁻¹ * x.1.a) = d⁻¹ * (d⁻¹ * (x.1.a * x.1.d)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
      have h2 : d⁻¹ * x.1.b * (d⁻¹ * x.1.c) = d⁻¹ * (d⁻¹ * (x.1.b * x.1.c)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
      rw [h1, h2, ← mul_sub, ← mul_sub]
      change d⁻¹ * (d⁻¹ * d) = d⁻¹
      rw [inv_mul_cancel₀ x.2, mul_one]
    rw [hdet]
    exact inv_ne_zero x.2⟩

/-- Multiplication on `PGL_2(F)` induced from `GL_2(F)`. -/
def pgl2Mul {F : Type} [Field F] : PGL2 F → PGL2 F → PGL2 F :=
  Quotient.lift₂ (fun x y => Quotient.mk (pgl2Setoid F) (gl2Mul x y)) (by
    intro x1 y1 x2 y2 ⟨c1, ha1, hb1, hc1, hd1⟩ ⟨c2, ha2, hb2, hc2, hd2⟩
    apply Quotient.sound
    refine ⟨uMul c1 c2, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [gl2Mul, mat2Mul, uMul, ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2, mul_add]
       congr 1 <;> simp only [mul_left_comm, mul_comm]))

/-- Inverse on `PGL_2(F)` induced from `GL_2(F)`. -/
def pgl2Inv {F : Type} [Field F] : PGL2 F → PGL2 F :=
  Quotient.lift (fun x => Quotient.mk (pgl2Setoid F) (gl2Inv x)) (by
    intro x y ⟨c, ha, hb, hc, hd⟩
    apply Quotient.sound
    have hdy : det2 y.1 = c.1 * c.1 * det2 x.1 := by
      unfold det2; rw [ha, hb, hc, hd, mul_sub]
      congr 1 <;> simp only [mul_left_comm, mul_comm]
    have hinv : (det2 y.1)⁻¹ = c.1⁻¹ * c.1⁻¹ * (det2 x.1)⁻¹ := by
      rw [hdy, mul_inv, mul_inv]
    have hcancel : ∀ z : F, c.1⁻¹ * c.1⁻¹ * (det2 x.1)⁻¹ * (c.1 * z) =
        c.1⁻¹ * ((det2 x.1)⁻¹ * z) := fun z => by
      calc c.1⁻¹ * c.1⁻¹ * (det2 x.1)⁻¹ * (c.1 * z)
          = c.1⁻¹ * (c.1⁻¹ * c.1) * ((det2 x.1)⁻¹ * z) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = c.1⁻¹ * 1 * ((det2 x.1)⁻¹ * z) := by rw [inv_mul_cancel₀ c.2]
        _ = c.1⁻¹ * ((det2 x.1)⁻¹ * z) := by rw [mul_one]
    refine ⟨uInv c, ?_, ?_, ?_, ?_⟩
    · simp only [gl2Inv, uInv, hd, hinv, hcancel]
    · simp only [gl2Inv, uInv, hb, hinv, hcancel, mul_neg]
    · simp only [gl2Inv, uInv, hc, hinv, hcancel, mul_neg]
    · simp only [gl2Inv, uInv, ha, hinv, hcancel])

/-- Group structure on `PGL_2(F)`. -/
def pgl2Grp (F : Type) [Field F] : GrpStruct (PGL2 F) where
  one := Quotient.mk (pgl2Setoid F) gl2One
  mul := pgl2Mul
  inv := pgl2Inv
  mul_assoc := fun x y z => by
    refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
    apply Quotient.sound
    refine ⟨uOne, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [gl2Mul, mat2Mul, uOne, one_mul, add_mul, mul_add, mul_assoc,
        add_assoc, add_left_comm])
  one_mul := fun x => by
    refine Quotient.inductionOn x (fun a => ?_)
    apply Quotient.sound
    refine ⟨uOne, ?_, ?_, ?_, ?_⟩ <;> simp [gl2Mul, gl2One, mat2Mul, mat2One, uOne]
  mul_one := fun x => by
    refine Quotient.inductionOn x (fun a => ?_)
    apply Quotient.sound
    refine ⟨uOne, ?_, ?_, ?_, ?_⟩ <;> simp [gl2Mul, gl2One, mat2Mul, mat2One, uOne]
  inv_mul := fun x => by
    refine Quotient.inductionOn x (fun a => ?_)
    apply Quotient.sound
    have ha : det2 a.1 ≠ 0 := a.2
    refine ⟨uOne, ?_, ?_, ?_, ?_⟩
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [neg_mul, ← sub_eq_add_neg, mul_assoc, mul_assoc, ← mul_sub, mul_comm a.1.d a.1.a]
      exact (inv_mul_cancel₀ ha).symm
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [neg_mul, mul_assoc, mul_assoc, mul_comm a.1.d a.1.b, add_neg_cancel]
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [neg_mul, mul_assoc, mul_assoc, mul_comm a.1.a a.1.c, neg_add_cancel]
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [neg_mul, add_comm, ← sub_eq_add_neg, mul_assoc, mul_assoc, ← mul_sub, mul_comm a.1.c a.1.b]
      exact (inv_mul_cancel₀ ha).symm
  mul_inv := fun x => by
    refine Quotient.inductionOn x (fun a => ?_)
    apply Quotient.sound
    have ha : det2 a.1 ≠ 0 := a.2
    refine ⟨uOne, ?_, ?_, ?_, ?_⟩
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [mul_neg, ← sub_eq_add_neg, mul_left_comm a.1.a, mul_left_comm a.1.b, ← mul_sub]
      exact (inv_mul_cancel₀ ha).symm
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [mul_neg, mul_left_comm a.1.a, mul_left_comm a.1.b, mul_comm a.1.b a.1.a, neg_add_cancel]
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [mul_neg, mul_left_comm a.1.c, mul_left_comm a.1.d, mul_comm a.1.d a.1.c, add_neg_cancel]
    · simp only [gl2Mul, gl2Inv, gl2One, mat2Mul, mat2One, uOne, one_mul]
      rw [mul_neg, add_comm, ← sub_eq_add_neg, mul_left_comm a.1.d, mul_left_comm a.1.c,
        ← mul_sub, mul_comm a.1.d a.1.a, mul_comm a.1.c a.1.b]
      exact (inv_mul_cancel₀ ha).symm

/-- Swap coordinates `i` and `j` of a torus point `t ∈ (Fˣ)^n`. -/
def swapCoord {F : Type} [Field F] {n : Nat} (i j : Fin n) (t : TorusPt F n) : TorusPt F n :=
  fun k => if k = i then t j else if k = j then t i else t k

/-! ### Main Theorem -/

/-- **Main Theorem (MathOverflow 424378: Characters of Tori in Finite Reductive Groups)**:

    1. **General Affirmative Theorem (Connected Centre)**: For any finite field `F` of
       cardinality `q = p^f` (`p ≥ 2`, `f ≥ 1`), any split reductive group `G` over `F`
       with connected centre (`HasConnectedCentre rd p`), and any abelian group `A`:
       - Every `W`-invariant character `θ : T(F) → A` vanishes on `T_sc(F)` and extends
         to a character `χ : G → A` vanishing on `Gsc`.
       - Conversely, every character `χ : G → A` restricts to a `W`-invariant character
         of `T(F)`.
       - If every character of `G` vanishes on `Gsc` (e.g. `Gsc ⊆ [G, G]`), the extension
         is unique.
    2. **Sharp Criterion Without Connected Centre**:
       - Whenever `AllRootsCoprime rd q` holds, every `W`-invariant character of `T(F)`
         extends to `G(F)`.
       - Conversely, if `q` is odd, some simple root `j₀` has all cocharacter pairings even,
         its coroot admits an integral functional `η` with `⟨η, α_{j₀}^∨⟩ = 1` and
         `2 ∣ ⟨η, α_k^∨⟩` for `k ≠ j₀`, and every character of `G` vanishes on `Gsc`,
         then there exists a `W`-invariant character `θ : T(F) → {±1}` that does NOT extend
         to `G(F)`.
    3. **Concrete `SL_2(F)` Dichotomy (Odd vs. Even Characteristic)**:
       - For every finite field `F` of odd cardinality `q ≥ 3` (`Z(SL_2) = μ_2` disconnected),
         there exists a non-trivial `W`-invariant character `θ : Fˣ → {±1}` that does NOT
         extend to any character of `SL_2(F)`.
       - For every finite field `F` of even cardinality `q ≥ 2` (char 2, `Z(SL_2)` connected),
         every `W`-invariant character `θ : Fˣ → A` is trivial and extends to `SL_2(F)`.
    4. **Concrete Positive Families `PGL_2(F)`, `GL_n(F)`, and `SL_n(F)` (`n ≥ 3`)**:
       - For `PGL_2(F)` over any field `F`, every `W`-invariant character `θ : Fˣ → A`
         (satisfying `θ(t⁻¹) = θ(t)`) extends to a character `χ : PGL_2(F) → A` via `det`.
       - For `GL_n(F)` (`n ≥ 1`), every `S_n`-invariant character `θ : (Fˣ)^n → A` factors
         through `prodUnits`, hence extends to any group `G` with a determinant homomorphism
         `detG : G → Fˣ` restricting to `prodUnits` on the diagonal torus.
       - For `SL_n(F)` (`n ≥ 3`), every `S_n`-invariant character on the determinant-1
         torus `{ t ∈ (Fˣ)^n | ∏ t_i = 1 }` is identically trivial. -/
theorem main :
    -- Part 1: General Split Reductive Group with Connected Centre (Affirmative Answer)
    (∀ (F : Type) [Field F] [DecidableEq F] (q p f : Nat)
       (_ : FinBij F q) (_ : 2 ≤ p) (_ : 1 ≤ f) (_ : q = p ^ f)
       (r nSimple : Nat) (rd : SplitRootDatum r nSimple) (G : Type)
       (srg : SplitReductiveGroup F r nSimple rd G)
       (_ : HasConnectedCentre rd p)
       (A : Type) (ab : AbGroup A),
       (∀ θ : TorusChar F r ab, IsWeylInvariant rd θ →
          (∀ t, InCorootTorus rd t → θ.toFun t = ab.one) ∧
          ∃ χ : GroupChar srg.grp ab, Extends srg θ χ ∧ ∀ s, srg.Gsc s → χ.toFun s = ab.one) ∧
       (∀ χ : GroupChar srg.grp ab,
          IsWeylInvariant rd
            ⟨fun t => χ.toFun (srg.ιT t),
             by rw [srg.ιT_one, χ.map_one],
             fun s t => by rw [srg.ιT_mul, χ.map_mul]⟩) ∧
       ((∀ (χ : GroupChar srg.grp ab) (s : G), srg.Gsc s → χ.toFun s = ab.one) →
          ∀ (θ : TorusChar F r ab) (χ1 χ2 : GroupChar srg.grp ab),
            Extends srg θ χ1 → Extends srg θ χ2 → ∀ g, χ1.toFun g = χ2.toFun g)) ∧
    -- Part 2: Exact Criterion (`AllRootsCoprime`) and Sharp Non-Extension Obstruction
    ((∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
        (_ : FinBij F q) (_ : 2 ≤ q)
        (r nSimple : Nat) (rd : SplitRootDatum r nSimple) (G : Type)
        (srg : SplitReductiveGroup F r nSimple rd G)
        (_ : AllRootsCoprime rd q)
        (A : Type) (ab : AbGroup A) (θ : TorusChar F r ab),
        IsWeylInvariant rd θ →
        ∃ χ : GroupChar srg.grp ab, Extends srg θ χ) ∧
     (∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
        (_ : FinBij F q) (_ : 3 ≤ q) (_ : q % 2 = 1)
        (r nSimple : Nat) (rd : SplitRootDatum r nSimple) (G : Type)
        (srg : SplitReductiveGroup F r nSimple rd G)
        (j0 : Fin nSimple) (η : Fin r → Int)
        (_ : ∀ lam : Fin r → Int, (2 : Int) ∣ pairing (rd.simpleRoot j0) lam)
        (_ : pairing η (rd.simpleCoroot j0) = 1)
        (_ : ∀ k : Fin nSimple, k ≠ j0 → (2 : Int) ∣ pairing η (rd.simpleCoroot k))
        (_ : ∀ (χ : GroupChar srg.grp signAbGroup) (s : G), srg.Gsc s → χ.toFun s = false),
        ∃ θ : TorusChar F r signAbGroup,
          IsWeylInvariant rd θ ∧
          ¬ ∃ χ : GroupChar srg.grp signAbGroup, Extends srg θ χ)) ∧
    -- Part 3: Concrete `SL_2(F)` Counterexample (All Odd `q ≥ 3`) & Char-2 Contrast
    ((∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
        (_ : FinBij F q) (_ : 3 ≤ q) (_ : q % 2 = 1),
        ∃ θ : UnitsF F → Bool,
          θ uOne = false ∧
          (∀ u v, θ (uMul u v) = xor (θ u) (θ v)) ∧
          (∀ u, θ (uInv u) = θ u) ∧
          (∃ u, θ u = true) ∧
          ¬ ∃ χ : GroupChar (sl2Grp F) signAbGroup, ∀ u, χ.toFun (sl2Diag u) = θ u) ∧
     (∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
        (_ : FinBij F q) (_ : 2 ≤ q) (_ : q % 2 = 0)
        (A : Type) (ab : AbGroup A) (θ : UnitsF F → A),
        θ uOne = ab.one →
        (∀ u v, θ (uMul u v) = ab.mul (θ u) (θ v)) →
        (∀ u, θ (uInv u) = θ u) →
        (∀ u, θ u = ab.one) ∧
        ∃ χ : GroupChar (sl2Grp F) ab, ∀ u, χ.toFun (sl2Diag u) = θ u)) ∧
    -- Part 4: Concrete Positive Families `PGL_2(F)`, `GL_n(F)`, and `SL_n(F)` (`n ≥ 3`)
    ((∀ (F : Type) [Field F] (A : Type) (ab : AbGroup A) (θ : UnitsF F → A),
        θ uOne = ab.one →
        (∀ u v, θ (uMul u v) = ab.mul (θ u) (θ v)) →
        (∀ u, θ (uInv u) = θ u) →
        ∃ χ : GroupChar (pgl2Grp F) ab, ∀ u, χ.toFun (pgl2Diag u) = θ u) ∧
     (∀ (F : Type) [Field F] (n : Nat) (_ : 1 ≤ n)
        (G : Type) (grp : GrpStruct G)
        (detG : G → UnitsF F)
        (_ : detG grp.one = uOne)
        (_ : ∀ x y, detG (grp.mul x y) = uMul (detG x) (detG y))
        (diagG : TorusPt F n → G)
        (_ : ∀ t, detG (diagG t) = prodUnits t)
        (A : Type) (ab : AbGroup A) (θ : TorusChar F n ab),
        (∀ (i j : Fin n) (t : TorusPt F n), θ.toFun (swapCoord i j t) = θ.toFun t) →
        ∃ χ : GroupChar grp ab, ∀ t, χ.toFun (diagG t) = θ.toFun t) ∧
     (∀ (F : Type) [Field F] (n : Nat) (_ : 3 ≤ n)
        (A : Type) (ab : AbGroup A)
        (θ : { t : TorusPt F n // prodUnits t = uOne } → A),
        (∀ s t h1 h2 h3, θ ⟨tMul s t, h3⟩ = ab.mul (θ ⟨s, h1⟩) (θ ⟨t, h2⟩)) →
        (∀ (i j : Fin n) (t : TorusPt F n) (ht : prodUnits t = uOne)
           (hswap : prodUnits (swapCoord i j t) = uOne),
           θ ⟨swapCoord i j t, hswap⟩ = θ ⟨t, ht⟩) →
        ∀ t : { t : TorusPt F n // prodUnits t = uOne }, θ t = ab.one)) := by
  sorry

end OMA.S_mo_424378
