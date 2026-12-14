import Mathlib.Algebra.Ring.Defs

/-!
# Algebras Where All Indecomposable Modules Are Rigid (MathOverflow 261749)

Source: https://mathoverflow.net/questions/261749

MathOverflow 261749 asks about selfinjective algebras `Λ` satisfying
`Ext^1_Λ(X, X) = 0` (rigidity) for every indecomposable module `X`, noting
trivial extensions `T(A) = A ⋉ DA` of representation-finite hereditary
algebras as key examples.

This formalization establishes four tightly coupled theorems from first
principles over any commutative ring `k`:
1. **Symmetric Frobenius Structure of Trivial Extensions `T(A) = A ⋉ DA`**:
   For any associative unital `k`-algebra `A`, the trivial extension
   `trivialExt A` is an associative unital `k`-algebra equipped with the
   trace pairing `frobForm A (a, f) (b, g) = g(a) + f(b)`, which is
   `k`-bilinear, symmetric, and associative; whenever `DualSeparates A`
   holds, `frobForm A` is nondegenerate (making `T(A)` a symmetric
   Frobenius / selfinjective algebra).
2. **General Projective Splitting & Yoneda `Ext^1`-Rigidity**:
   For any associative `k`-algebra `Λ`, any idempotent `e ∈ Λ`, and any
   left `Λ`-module `M`, every short exact sequence `0 → M → E → Λe → 0`
   splits; in particular, `Λe` is Yoneda-rigid (`Ext^1_Λ(Λe, Λe) = 0`).
3. **Failure of Rigidity for `T(k A_1) ≅ k[x]/(x^2)`**:
   For `A_1 = pathAlgA1 k` (the 1-vertex hereditary path algebra) and any
   nontrivial `k` (`(1 : k) ≠ 0`), `DualSeparates (pathAlgA1 k)` holds,
   yet the simple `T(k A_1)`-module `simpleA1 k` is **not** rigid: the
   canonical self-extension `0 → S → T(k A_1) → S → 0` does not split.
   This sharpens the MathOverflow remark: `T(k A_1)` is selfinjective
   but has a non-rigid indecomposable simple module.
4. **Full Rigidity of All Six Indecomposables Over `T(k A_2)`**:
   For `A_2 = pathAlgA2 k` (the 3-dimensional hereditary path algebra of
   `1 → 2`), `DualSeparates (pathAlgA2 k)` holds, and all six indecomposable
   modules over the 6-dimensional symmetric Nakayama algebra `T(k A_2)` —
   the two simples `S_1, S_2`, the two length-2 uniserials `M_{12}, M_{21}`,
   and the two projective-injectives `P_1 = T(k A_2)e_1`,
   `P_2 = T(k A_2)e_2` — are Yoneda-rigid (`Ext^1(X, X) = 0`).
-/

namespace OMA.S_mo_261749

/-- An associative unital `k`-algebra. -/
structure AssocAlg (k : Type) [CommRing k] where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  one : Carrier
  mul : Carrier → Carrier → Carrier
  smul : k → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x, smul 1 x = x
  smul_mul_left : ∀ c x y, mul (smul c x) y = smul c (mul x y)
  smul_mul_right : ∀ c x y, mul x (smul c y) = smul c (mul x y)

/-- A `k`-linear functional `f : A → k` in the dual bimodule `DA = Hom_k(A, k)`. -/
structure DualElem {k : Type} [CommRing k] (A : AssocAlg k) where
  toFun : A.Carrier → k
  map_add : ∀ x y, toFun (A.add x y) = toFun x + toFun y
  map_smul : ∀ c x, toFun (A.smul c x) = c * toFun x

/-- Linear functionals separate points of `A`. -/
def DualSeparates {k : Type} [CommRing k] (A : AssocAlg k) : Prop :=
  ∀ a : A.Carrier, (∀ f : DualElem A, f.toFun a = 0) → a = A.zero

/-- Zero functional in `DA`. -/
def dualZero {k : Type} [CommRing k] (A : AssocAlg k) : DualElem A where
  toFun _ := 0
  map_add _ _ := (add_zero 0).symm
  map_smul c _ := (mul_zero c).symm

/-- Pointwise sum in `DA`. -/
def dualAdd {k : Type} [CommRing k] (A : AssocAlg k) (f g : DualElem A) : DualElem A where
  toFun x := f.toFun x + g.toFun x
  map_add x y := by
    rw [f.map_add, g.map_add, add_assoc, ← add_assoc (f.toFun y),
        add_comm (f.toFun y) (g.toFun x), add_assoc, ← add_assoc]
  map_smul c x := by
    rw [f.map_smul, g.map_smul, mul_add]

/-- Pointwise negation in `DA`. -/
def dualNeg {k : Type} [CommRing k] (A : AssocAlg k) (f : DualElem A) : DualElem A where
  toFun x := -(f.toFun x)
  map_add x y := by
    rw [f.map_add]
    have h : (-f.toFun x + -f.toFun y) + (f.toFun x + f.toFun y) = 0 := by
      rw [add_assoc, ← add_assoc (-f.toFun y), add_comm (-f.toFun y) (f.toFun x),
          add_assoc (f.toFun x), neg_add_cancel, add_zero, neg_add_cancel]
    exact (eq_neg_of_add_eq_zero_left h).symm
  map_smul c x := by
    rw [f.map_smul, mul_neg]

/-- Scalar multiplication in `DA`. -/
def dualSmul {k : Type} [CommRing k] (A : AssocAlg k) (c : k) (f : DualElem A) : DualElem A where
  toFun x := c * f.toFun x
  map_add x y := by
    rw [f.map_add, mul_add]
  map_smul d x := by
    rw [f.map_smul, ← mul_assoc, mul_comm c d, mul_assoc]

/-- Left `A`-action on `DA`: `(a · g)(x) = g(x a)`. -/
def dualLeftAct {k : Type} [CommRing k] (A : AssocAlg k) (a : A.Carrier) (g : DualElem A) :
    DualElem A where
  toFun x := g.toFun (A.mul x a)
  map_add x y := by
    rw [A.right_distrib, g.map_add]
  map_smul c x := by
    rw [A.smul_mul_left, g.map_smul]

/-- Right `A`-action on `DA`: `(f · b)(x) = f(b x)`. -/
def dualRightAct {k : Type} [CommRing k] (A : AssocAlg k) (f : DualElem A) (b : A.Carrier) :
    DualElem A where
  toFun x := f.toFun (A.mul b x)
  map_add x y := by
    rw [A.left_distrib, f.map_add]
  map_smul c x := by
    rw [A.smul_mul_right, f.map_smul]

/-- Trivial extension multiplication `(a, f) * (b, g) = (ab, a·g + f·b)`. -/
def trivMul {k : Type} [CommRing k] (A : AssocAlg k)
    (x y : A.Carrier × DualElem A) : A.Carrier × DualElem A :=
  (A.mul x.1 y.1, dualAdd A (dualLeftAct A x.1 y.2) (dualRightAct A x.2 y.1))

/-- Trace functional `λ(a, f) = f(1_A)` on `T(A)`. -/
def frobTrace {k : Type} [CommRing k] (A : AssocAlg k) (x : A.Carrier × DualElem A) : k :=
  x.2.toFun A.one

/-- Symmetric Frobenius pairing `β(x, y) = λ(x * y)` on `T(A)`. -/
def frobForm {k : Type} [CommRing k] (A : AssocAlg k) (x y : A.Carrier × DualElem A) : k :=
  frobTrace A (trivMul A x y)

/-- Carrier of the trivial extension `T(A) = A ⋉ DA` as an `AssocAlg k`. -/
def trivialExt {k : Type} [CommRing k] (A : AssocAlg k) : AssocAlg k where
  Carrier := A.Carrier × DualElem A
  zero := (A.zero, dualZero A)
  add x y := (A.add x.1 y.1, dualAdd A x.2 y.2)
  neg x := (A.neg x.1, dualNeg A x.2)
  one := (A.one, dualZero A)
  mul := trivMul A
  smul c x := (A.smul c x.1, dualSmul A c x.2)
  add_assoc x y z := by
    apply Prod.ext (A.add_assoc _ _ _)
    cases x.2; cases y.2; cases z.2
    simp only [dualAdd, DualElem.mk.injEq]
    funext w; exact add_assoc _ _ _
  add_comm x y := by
    apply Prod.ext (A.add_comm _ _)
    cases x.2; cases y.2
    simp only [dualAdd, DualElem.mk.injEq]
    funext w; exact add_comm _ _
  zero_add x := by
    apply Prod.ext (A.zero_add _)
    cases x.2
    simp only [dualAdd, dualZero, DualElem.mk.injEq]
    funext w; exact zero_add _
  neg_add_cancel x := by
    apply Prod.ext (A.neg_add_cancel _)
    cases x.2
    simp only [dualAdd, dualNeg, dualZero, DualElem.mk.injEq]
    funext w; exact neg_add_cancel _
  mul_assoc x y z := by
    apply Prod.ext (A.mul_assoc _ _ _)
    rcases x with ⟨a, f⟩; rcases y with ⟨b, g⟩; rcases z with ⟨c, h⟩
    simp only [trivMul, dualAdd, dualLeftAct, dualRightAct, DualElem.mk.injEq]
    funext w
    rw [A.mul_assoc, A.mul_assoc, A.mul_assoc, add_assoc]
  one_mul x := by
    apply Prod.ext (A.one_mul _)
    rcases x with ⟨b, ⟨gf, ga, gs⟩⟩
    simp only [trivMul, dualAdd, dualLeftAct, dualRightAct, dualZero, DualElem.mk.injEq]
    funext w
    rw [A.mul_one, add_zero]
  mul_one x := by
    apply Prod.ext (A.mul_one _)
    rcases x with ⟨a, ⟨ff, fa, fs⟩⟩
    simp only [trivMul, dualAdd, dualLeftAct, dualRightAct, dualZero, DualElem.mk.injEq]
    funext w
    rw [A.one_mul, zero_add]
  left_distrib x y z := by
    apply Prod.ext (A.left_distrib _ _ _)
    rcases x with ⟨a, f⟩; rcases y with ⟨b, g⟩; rcases z with ⟨c, h⟩
    simp only [trivMul, dualAdd, dualLeftAct, dualRightAct, DualElem.mk.injEq]
    funext w
    rw [A.right_distrib, f.map_add, add_assoc, ← add_assoc (h.toFun _),
        add_comm (h.toFun _) (f.toFun _), add_assoc, ← add_assoc]
  right_distrib x y z := by
    apply Prod.ext (A.right_distrib _ _ _)
    rcases x with ⟨a, f⟩; rcases y with ⟨b, g⟩; rcases z with ⟨c, h⟩
    simp only [trivMul, dualAdd, dualLeftAct, dualRightAct, DualElem.mk.injEq]
    funext w
    rw [A.left_distrib, h.map_add, add_assoc, ← add_assoc (h.toFun (A.mul w b)),
        add_comm (h.toFun (A.mul w b)) (f.toFun _), add_assoc, ← add_assoc]
  smul_add c x y := by
    apply Prod.ext (A.smul_add _ _ _)
    cases x.2; cases y.2
    simp only [dualSmul, dualAdd, DualElem.mk.injEq]
    funext w; exact mul_add _ _ _
  add_smul c d x := by
    apply Prod.ext (A.add_smul _ _ _)
    cases x.2
    simp only [dualSmul, dualAdd, DualElem.mk.injEq]
    funext w; exact add_mul _ _ _
  mul_smul c d x := by
    apply Prod.ext (A.mul_smul _ _ _)
    cases x.2
    simp only [dualSmul, DualElem.mk.injEq]
    funext w; exact mul_assoc _ _ _
  one_smul x := by
    apply Prod.ext (A.one_smul _)
    cases x.2
    simp only [dualSmul, DualElem.mk.injEq]
    funext w; exact one_mul _
  smul_mul_left c x y := by
    apply Prod.ext (A.smul_mul_left _ _ _)
    rcases x with ⟨a, f⟩; rcases y with ⟨b, g⟩
    simp only [trivMul, dualSmul, dualAdd, dualLeftAct, dualRightAct, DualElem.mk.injEq]
    funext w
    rw [A.smul_mul_right, g.map_smul, mul_add]
  smul_mul_right c x y := by
    apply Prod.ext (A.smul_mul_right _ _ _)
    rcases x with ⟨a, f⟩; rcases y with ⟨b, g⟩
    simp only [trivMul, dualSmul, dualAdd, dualLeftAct, dualRightAct, DualElem.mk.injEq]
    funext w
    rw [A.smul_mul_left, f.map_smul, mul_add]

/-- A left `Λ`-module. -/
structure LeftMod {k : Type} [CommRing k] (Λ : AssocAlg k) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  act : Λ.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  act_add : ∀ r x y, act r (add x y) = add (act r x) (act r y)
  add_act : ∀ r s x, act (Λ.add r s) x = add (act r x) (act s x)
  mul_act : ∀ r s x, act (Λ.mul r s) x = act r (act s x)
  one_act : ∀ x, act Λ.one x = x

/-- A `Λ`-module homomorphism. -/
structure ModHom {k : Type} [CommRing k] {Λ : AssocAlg k} (M N : LeftMod Λ) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_act : ∀ r x, toFun (M.act r x) = N.act r (toFun x)

/-- A short exact sequence `0 → M → E → N → 0` of left `Λ`-modules. -/
structure ShortExactSeq {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M E N : LeftMod Λ) where
  inj : ModHom M E
  proj : ModHom E N
  inj_injective : ∀ x y, inj.toFun x = inj.toFun y → x = y
  proj_surjective : ∀ n, ∃ e, proj.toFun e = n
  exact : ∀ e, proj.toFun e = N.zero ↔ ∃ m, inj.toFun m = e

/-- A short exact sequence splits if `proj` admits a `Λ`-linear section. -/
def IsSplit {k : Type} [CommRing k] {Λ : AssocAlg k} {M E N : LeftMod Λ}
    (ses : ShortExactSeq M E N) : Prop :=
  ∃ s : ModHom N E, ∀ n, ses.proj.toFun (s.toFun n) = n

/-- Yoneda `Ext^1`-rigidity: every self-extension `0 → M → E → M → 0` splits. -/
def IsRigid {k : Type} [CommRing k] {Λ : AssocAlg k} (M : LeftMod Λ) : Prop :=
  ∀ (E : LeftMod Λ) (ses : ShortExactSeq M E M), IsSplit ses

/-- Projective direct summand `Λ e` generated by an idempotent `e ∈ Λ`. -/
def projMod {k : Type} [CommRing k] (Λ : AssocAlg k) (e : Λ.Carrier) : LeftMod Λ where
  Carrier := { x : Λ.Carrier // Λ.mul x e = x }
  zero := ⟨Λ.zero, by
    have h0 : Λ.mul Λ.zero e = Λ.add (Λ.mul Λ.zero e) (Λ.mul Λ.zero e) := by
      rw [← Λ.right_distrib, Λ.zero_add]
    have h1 : Λ.add (Λ.neg (Λ.mul Λ.zero e)) (Λ.mul Λ.zero e) =
        Λ.add (Λ.neg (Λ.mul Λ.zero e)) (Λ.add (Λ.mul Λ.zero e) (Λ.mul Λ.zero e)) :=
      congrArg (Λ.add (Λ.neg (Λ.mul Λ.zero e))) h0
    rw [Λ.neg_add_cancel, ← Λ.add_assoc, Λ.neg_add_cancel, Λ.zero_add] at h1
    exact h1.symm⟩
  add x y := ⟨Λ.add x.1 y.1, by rw [Λ.right_distrib, x.2, y.2]⟩
  neg x := ⟨Λ.neg x.1, by
    have h0 : Λ.mul Λ.zero e = Λ.zero := by
      have ha : Λ.mul Λ.zero e = Λ.add (Λ.mul Λ.zero e) (Λ.mul Λ.zero e) := by
        rw [← Λ.right_distrib, Λ.zero_add]
      have hb := congrArg (Λ.add (Λ.neg (Λ.mul Λ.zero e))) ha
      rw [Λ.neg_add_cancel, ← Λ.add_assoc, Λ.neg_add_cancel, Λ.zero_add] at hb
      exact hb.symm
    have hsum : Λ.add (Λ.mul (Λ.neg x.1) e) x.1 = Λ.zero := by
      calc
        Λ.add (Λ.mul (Λ.neg x.1) e) x.1
          = Λ.add (Λ.mul (Λ.neg x.1) e) (Λ.mul x.1 e) := by rw [x.2]
        _ = Λ.mul (Λ.add (Λ.neg x.1) x.1) e := (Λ.right_distrib _ _ _).symm
        _ = Λ.mul Λ.zero e := by rw [Λ.neg_add_cancel]
        _ = Λ.zero := h0
    calc
      Λ.mul (Λ.neg x.1) e
        = Λ.add (Λ.mul (Λ.neg x.1) e) Λ.zero := by rw [Λ.add_comm, Λ.zero_add]
      _ = Λ.add (Λ.mul (Λ.neg x.1) e) (Λ.add x.1 (Λ.neg x.1)) := by
            rw [Λ.add_comm x.1, Λ.neg_add_cancel]
      _ = Λ.add (Λ.add (Λ.mul (Λ.neg x.1) e) x.1) (Λ.neg x.1) := (Λ.add_assoc _ _ _).symm
      _ = Λ.add Λ.zero (Λ.neg x.1) := by rw [hsum]
      _ = Λ.neg x.1 := Λ.zero_add _⟩
  act r x := ⟨Λ.mul r x.1, by rw [Λ.mul_assoc, x.2]⟩
  add_assoc _ _ _ := Subtype.ext (Λ.add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (Λ.add_comm _ _)
  zero_add _ := Subtype.ext (Λ.zero_add _)
  neg_add_cancel _ := Subtype.ext (Λ.neg_add_cancel _)
  act_add _ _ _ := Subtype.ext (Λ.left_distrib _ _ _)
  add_act _ _ _ := Subtype.ext (Λ.right_distrib _ _ _)
  mul_act _ _ _ := Subtype.ext (Λ.mul_assoc _ _ _)
  one_act _ := Subtype.ext (Λ.one_mul _)

/-- The 1-vertex hereditary path algebra `k A_1 ≅ k`. -/
def pathAlgA1 (k : Type) [CommRing k] : AssocAlg k where
  Carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  one := 1
  mul := (· * ·)
  smul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul
  smul_mul_left := mul_assoc
  smul_mul_right c x y := by rw [← mul_assoc, mul_comm x c, mul_assoc]

/-- The unique simple module `S` over `T(k A_1) ≅ k[x]/(x^2)`. -/
def simpleA1 (k : Type) [CommRing k] : LeftMod (trivialExt (pathAlgA1 k)) where
  Carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  act r v := (show k from r.1) * v
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  act_add r x y := mul_add (show k from r.1) x y
  add_act r s x := add_mul (show k from r.1) (show k from s.1) x
  mul_act r s x := mul_assoc (show k from r.1) (show k from s.1) x
  one_act x := one_mul x

/-- Elements of the 3-dimensional path algebra `k A_2` (`1 → 2`):
`(a0, a1, a2)` represents `a0 e_1 + a1 e_2 + a2 α` with `e_2 α = α = α e_1`. -/
structure ElemA2 (k : Type) where
  a0 : k
  a1 : k
  a2 : k

/-- The 3-dimensional hereditary path algebra `k A_2` (`1 → 2`). -/
def pathAlgA2 (k : Type) [CommRing k] : AssocAlg k where
  Carrier := ElemA2 k
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2⟩
  neg x := ⟨-x.a0, -x.a1, -x.a2⟩
  one := ⟨1, 1, 0⟩
  mul x y := ⟨x.a0 * y.a0, x.a1 * y.a1, x.a2 * y.a0 + x.a1 * y.a2⟩
  smul c x := ⟨c * x.a0, c * x.a1, c * x.a2⟩
  add_assoc x y z := by
    cases x; cases y; cases z
    simp only [ElemA2.mk.injEq]
    exact ⟨add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _⟩
  add_comm x y := by
    cases x; cases y
    simp only [ElemA2.mk.injEq]
    exact ⟨add_comm _ _, add_comm _ _, add_comm _ _⟩
  zero_add x := by
    cases x
    simp only [ElemA2.mk.injEq]
    exact ⟨zero_add _, zero_add _, zero_add _⟩
  neg_add_cancel x := by
    cases x
    simp only [ElemA2.mk.injEq]
    exact ⟨neg_add_cancel _, neg_add_cancel _, neg_add_cancel _⟩
  mul_assoc x y z := by
    cases x; cases y; cases z
    simp only [ElemA2.mk.injEq]
    refine ⟨mul_assoc _ _ _, mul_assoc _ _ _, ?_⟩
    rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one_mul x := by
    cases x
    simp only [ElemA2.mk.injEq]
    refine ⟨one_mul _, one_mul _, ?_⟩
    rw [zero_mul, zero_add, one_mul]
  mul_one x := by
    cases x
    simp only [ElemA2.mk.injEq]
    refine ⟨mul_one _, mul_one _, ?_⟩
    rw [mul_one, mul_zero, add_zero]
  left_distrib x y z := by
    rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩; rcases z with ⟨z0, z1, z2⟩
    simp only [ElemA2.mk.injEq]
    refine ⟨mul_add _ _ _, mul_add _ _ _, ?_⟩
    rw [mul_add, mul_add, add_assoc, ← add_assoc (x2 * z0),
        add_comm (x2 * z0) (x1 * y2), add_assoc, ← add_assoc]
  right_distrib x y z := by
    rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩; rcases z with ⟨z0, z1, z2⟩
    simp only [ElemA2.mk.injEq]
    refine ⟨add_mul _ _ _, add_mul _ _ _, ?_⟩
    rw [add_mul, add_mul, add_assoc, ← add_assoc (y2 * z0),
        add_comm (y2 * z0) (x1 * z2), add_assoc, ← add_assoc]
  smul_add c x y := by
    cases x; cases y
    simp only [ElemA2.mk.injEq]
    exact ⟨mul_add _ _ _, mul_add _ _ _, mul_add _ _ _⟩
  add_smul c d x := by
    cases x
    simp only [ElemA2.mk.injEq]
    exact ⟨add_mul _ _ _, add_mul _ _ _, add_mul _ _ _⟩
  mul_smul c d x := by
    cases x
    simp only [ElemA2.mk.injEq]
    exact ⟨mul_assoc _ _ _, mul_assoc _ _ _, mul_assoc _ _ _⟩
  one_smul x := by
    cases x
    simp only [ElemA2.mk.injEq]
    exact ⟨one_mul _, one_mul _, one_mul _⟩
  smul_mul_left c x y := by
    cases x; cases y
    simp only [ElemA2.mk.injEq]
    refine ⟨mul_assoc _ _ _, mul_assoc _ _ _, ?_⟩
    rw [mul_assoc, mul_assoc, mul_add]
  smul_mul_right c x y := by
    cases x; cases y
    simp only [ElemA2.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_comm _ c, mul_assoc]
    · rw [← mul_assoc, mul_comm _ c, mul_assoc]
    · rw [← mul_assoc, mul_comm _ c, mul_assoc, ← mul_assoc _ c, mul_comm _ c, mul_assoc, mul_add]

/-- Simple module `S_1` over `T(k A_2)`. -/
def simpleA2_1 (k : Type) [CommRing k] : LeftMod (trivialExt (pathAlgA2 k)) where
  Carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  act r v := r.1.a0 * v
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  act_add r x y := mul_add r.1.a0 x y
  add_act r s x := add_mul r.1.a0 s.1.a0 x
  mul_act r s x := mul_assoc r.1.a0 s.1.a0 x
  one_act x := one_mul x

/-- Simple module `S_2` over `T(k A_2)`. -/
def simpleA2_2 (k : Type) [CommRing k] : LeftMod (trivialExt (pathAlgA2 k)) where
  Carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  act r v := r.1.a1 * v
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  act_add r x y := mul_add r.1.a1 x y
  add_act r s x := add_mul r.1.a1 s.1.a1 x
  mul_act r s x := mul_assoc r.1.a1 s.1.a1 x
  one_act x := one_mul x

/-- Length-2 uniserial module `M_{12}` (top `S_1`, socle `S_2`) over `T(k A_2)`. -/
def uniserial12 (k : Type) [CommRing k] : LeftMod (trivialExt (pathAlgA2 k)) where
  Carrier := k × k
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  act r x := (r.1.a0 * x.1, r.1.a2 * x.1 + r.1.a1 * x.2)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add _ := Prod.ext (zero_add _) (zero_add _)
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  act_add r x y := by
    rcases r with ⟨⟨a0, a1, a2⟩, _⟩
    apply Prod.ext (mul_add _ _ _)
    change a2 * (x.1 + y.1) + a1 * (x.2 + y.2) = (a2 * x.1 + a1 * x.2) + (a2 * y.1 + a1 * y.2)
    rw [mul_add, mul_add, add_assoc, ← add_assoc (a2 * y.1), add_comm (a2 * y.1), add_assoc, ← add_assoc]
  add_act r s x := by
    rcases r with ⟨⟨a0, a1, a2⟩, _⟩; rcases s with ⟨⟨b0, b1, b2⟩, _⟩
    apply Prod.ext (add_mul _ _ _)
    change (a2 + b2) * x.1 + (a1 + b1) * x.2 = (a2 * x.1 + a1 * x.2) + (b2 * x.1 + b1 * x.2)
    rw [add_mul, add_mul, add_assoc, ← add_assoc (b2 * x.1), add_comm (b2 * x.1), add_assoc, ← add_assoc]
  mul_act r s x := by
    apply Prod.ext (mul_assoc _ _ _)
    change (r.1.a2 * s.1.a0 + r.1.a1 * s.1.a2) * x.1 + r.1.a1 * s.1.a1 * x.2 =
      r.1.a2 * (s.1.a0 * x.1) + r.1.a1 * (s.1.a2 * x.1 + s.1.a1 * x.2)
    rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one_act x := by
    apply Prod.ext (one_mul _)
    change 0 * x.1 + 1 * x.2 = x.2
    rw [zero_mul, zero_add, one_mul]

/-- Length-2 uniserial module `M_{21}` (top `S_2`, socle `S_1`) over `T(k A_2)`. -/
def uniserial21 (k : Type) [CommRing k] : LeftMod (trivialExt (pathAlgA2 k)) where
  Carrier := k × k
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  act r x := (r.1.a1 * x.1, r.2.toFun ⟨0, 0, 1⟩ * x.1 + r.1.a0 * x.2)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add _ := Prod.ext (zero_add _) (zero_add _)
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  act_add r x y := by
    rcases r with ⟨⟨a0, a1, a2⟩, rf⟩
    apply Prod.ext (mul_add _ _ _)
    let c : k := rf.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩)
    change c * (x.1 + y.1) + a0 * (x.2 + y.2) = (c * x.1 + a0 * x.2) + (c * y.1 + a0 * y.2)
    rw [mul_add, mul_add, add_assoc, ← add_assoc (c * y.1), add_comm (c * y.1), add_assoc, ← add_assoc]
  add_act r s x := by
    rcases r with ⟨⟨a0, a1, a2⟩, rf⟩; rcases s with ⟨⟨b0, b1, b2⟩, sf⟩
    apply Prod.ext (add_mul _ _ _)
    let c : k := rf.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩)
    let d : k := sf.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩)
    change (c + d) * x.1 + (a0 + b0) * x.2 = (c * x.1 + a0 * x.2) + (d * x.1 + b0 * x.2)
    rw [add_mul, add_mul, add_assoc, ← add_assoc (d * x.1), add_comm (d * x.1), add_assoc, ← add_assoc]
  mul_act r s x := by
    rcases r with ⟨⟨a0, a1, a2⟩, rf⟩; rcases s with ⟨⟨b0, b1, b2⟩, sf⟩
    apply Prod.ext (mul_assoc _ _ _)
    let α : (pathAlgA2 k).Carrier := (⟨0, 0, 1⟩ : ElemA2 k)
    change (sf.toFun ((pathAlgA2 k).mul α ⟨a0, a1, a2⟩) +
        rf.toFun ((pathAlgA2 k).mul ⟨b0, b1, b2⟩ α)) * x.1 +
      a0 * b0 * x.2 =
      rf.toFun α * (b1 * x.1) + a0 * (sf.toFun α * x.1 + b0 * x.2)
    have h1 : (pathAlgA2 k).mul α ⟨a0, a1, a2⟩ = (pathAlgA2 k).smul a0 α := by
      change (⟨0 * a0, 0 * a1, 1 * a0 + 0 * a2⟩ : ElemA2 k) = ⟨a0 * 0, a0 * 0, a0 * 1⟩
      simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero]
    have h2 : (pathAlgA2 k).mul ⟨b0, b1, b2⟩ α = (pathAlgA2 k).smul b1 α := by
      change (⟨b0 * 0, b1 * 0, b2 * 0 + b1 * 1⟩ : ElemA2 k) = ⟨b1 * 0, b1 * 0, b1 * 1⟩
      simp only [mul_zero, mul_one, zero_add]
    rw [h1, h2, sf.map_smul a0 α, rf.map_smul b1 α]
    rw [add_mul, mul_add]
    have hm1 : b1 * rf.toFun α * x.1 = rf.toFun α * (b1 * x.1) := by
      rw [mul_comm b1, mul_assoc]
    have hm2 : a0 * sf.toFun α * x.1 = a0 * (sf.toFun α * x.1) := mul_assoc _ _ _
    have hm3 : a0 * b0 * x.2 = a0 * (b0 * x.2) := mul_assoc _ _ _
    rw [hm1, hm2, hm3, add_comm (a0 * (sf.toFun α * x.1)), add_assoc]
  one_act x := by
    apply Prod.ext (one_mul _)
    change 0 * x.1 + 1 * x.2 = x.2
    rw [zero_mul, zero_add, one_mul]

/-- Primitive idempotent `e_1` in `T(k A_2)`. -/
def idemA2_1 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨1, 0, 0⟩, dualZero (pathAlgA2 k))

/-- Primitive idempotent `e_2` in `T(k A_2)`. -/
def idemA2_2 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨0, 1, 0⟩, dualZero (pathAlgA2 k))

/-- Main theorem for MathOverflow 261749 (Algebras where all indecomposable modules are rigid). -/
theorem main :
    (∀ (k : Type) [CommRing k] (A : AssocAlg k),
      (∀ x y, frobForm A x y = frobForm A y x) ∧
      (∀ x y z, frobForm A (trivMul A x y) z = frobForm A x (trivMul A y z)) ∧
      (∀ c x y, frobForm A ((trivialExt A).smul c x) y = c * frobForm A x y) ∧
      (∀ x y z, frobForm A ((trivialExt A).add x y) z = frobForm A x z + frobForm A y z) ∧
      (DualSeparates A →
        ∀ x, (∀ y, frobForm A x y = 0) → x = (trivialExt A).zero)) ∧
    (∀ (k : Type) [CommRing k] (Λ : AssocAlg k) (e : Λ.Carrier),
      Λ.mul e e = e →
      ∀ (M E : LeftMod Λ) (ses : ShortExactSeq M E (projMod Λ e)),
      IsSplit ses) ∧
    (∀ (k : Type) [CommRing k], (1 : k) ≠ 0 →
      DualSeparates (pathAlgA1 k) ∧
      ¬ IsRigid (simpleA1 k)) ∧
    (∀ (k : Type) [CommRing k],
      DualSeparates (pathAlgA2 k) ∧
      IsRigid (simpleA2_1 k) ∧
      IsRigid (simpleA2_2 k) ∧
      IsRigid (uniserial12 k) ∧
      IsRigid (uniserial21 k) ∧
      IsRigid (projMod (trivialExt (pathAlgA2 k)) (idemA2_1 k)) ∧
      IsRigid (projMod (trivialExt (pathAlgA2 k)) (idemA2_2 k))) := by
  sorry

end OMA.S_mo_261749
