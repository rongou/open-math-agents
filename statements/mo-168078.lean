import Mathlib.Logic.Basic

/-!
# MathOverflow 168078: Definition of Modules over `C_∞`-Algebras (Shuffle Relations)

Let `Λ` be a graded-commutative associative algebra (viewed as a `C_∞`-algebra with `m_i = 0` for
`i ≠ 2`, such as an exterior algebra `Λ(V)`), and let `M` be a right `A_∞`-module over `Λ` with
shifted bar structure maps `b_n^M : sM ⊗ (sΛ)^{⊗(n-1)} → sM` (`n ≥ 1`) satisfying the Stasheff
`A_∞`-module equations `(b^M)² = 0`.

The answer to MathOverflow 168078 is **yes**: a right `A_∞`-module `M` over a `C_∞`-algebra `Λ` is
a **`C_∞`-module** precisely when its higher structure maps `b_n^M` vanish on all graded
`(p, q)`-shuffles (`p, q ≥ 1`, `p + q = n - 1`) of the shifted algebra inputs in `sΛ` (so that the
bar action factors through the Harrison / Lie coalgebra quotient `T^c(sΛ) / Sh(sΛ)`).

We formalize three first-principles theorems (using single-leaf `Mathlib.Logic.Basic`, with zero
proofs in this statement file):

1. **Graded Shuffle Symmetry (`(1, 2)` and `(2, 1)` Shuffles)**:
   For the shifted Koszul sign `koszulSign p q = (-1)^(p * q)`, the `(1, 2)`- and `(2, 1)`-shuffles
   satisfy `sh21Eval f q r p b c a = (-1)^(p*(q+r)) · sh12Eval f p q r a b c` in every `ZModData`.
2. **Stasheff–Shuffle Commutativity Theorem for `A_∞`- and `C_∞`-Modules**:
   Over any graded-commutative algebra `Λ` (where `b₂` vanishes on `(1, 1)`-shuffles of homogeneous
   elements of `sΛ`), every `A_∞`-module `M` satisfies the exact commutativity-defect identity
   `(b₂^M(b₂^M(x, a), b) + (-1)^(|sa||sb|) b₂^M(b₂^M(x, b), a)) + b₁^M(sh11 b₃^M) + sh11 b₃^M(b₁^M x) = 0`.
   Consequently, if `M` is a **`C_∞`-module** (`sh11 b₃^M = 0`), the Stasheff `n = 3` equation
   **forces** `b₂^M(b₂^M(x, a), b) + (-1)^(|sa||sb|) b₂^M(b₂^M(x, b), a) = 0` on the nose.
   Moreover, every strict dg-module (`b₃^M = 0`) over `Λ` is automatically a `C_∞`-module.
3. **Explicit Exterior Algebra `Λ_ℤ(e₁, e₂)` Realization, Non-Triviality & Strict Separation**:
   There exists a `ShiftedAlg` structure `A` on `Ext2Carrier = ℤ⁴` with shifted grading
   `ext2IsHomog` and décalage bar product `ext2BarMul` (`b₂(sa, sb) = (-1)^|a| s(a ∧ b)`) such that:
   (a) `IsCInftyAlg2 A` (the exterior algebra `Λ_ℤ(e₁, e₂)` is a `C_∞`-algebra);
   (b) there exists a **non-strict `C_∞`-module** `M₁` over `A` (`b₃ ≠ 0`, `IsCInftyMod3 M₁`);
   (c) there exists an **`A_∞`-module** `M₂` over `A` with `¬ IsCInftyMod3 M₂` — proving the
       `C_∞`-module shuffle relations are both consistent and strictly stronger than the
       `A_∞`-module axioms.
-/

namespace OMA.S_mo_168078

/-- The Koszul sign `(-1)^(p * q)` in `Int`. -/
def koszulSign (p q : Nat) : Int :=
  if p % 2 = 1 ∧ q % 2 = 1 then -1 else 1

/-- An abelian group (`ℤ`-module) used as the underlying space of shifted algebras and modules. -/
structure ZModData where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Int → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  neg_one_smul : ∀ x, smul (-1) x = neg x
  smul_zero : ∀ c, smul c zero = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)

/-- A graded `ℤ`-module with homogeneous elements of degree `d : Nat`. -/
structure GradedZMod extends ZModData where
  IsHomog : Nat → Carrier → Prop

/-- A shifted associative algebra `sΛ` (`b₁ = 0`, `b_≥3 = 0`) with bar product `b2 : sΛ → sΛ → sΛ`. -/
structure ShiftedAlg extends GradedZMod where
  b2 : Carrier → Carrier → Carrier
  b2_add_left : ∀ a b c, b2 (add a b) c = add (b2 a c) (b2 b c)
  b2_add_right : ∀ a b c, b2 a (add b c) = add (b2 a b) (b2 a c)
  b2_smul_left : ∀ k a b, b2 (smul k a) b = smul k (b2 a b)
  b2_smul_right : ∀ k a b, b2 a (smul k b) = smul k (b2 a b)

/-- A `C_∞`-algebra condition at arity 2 (graded-commutativity of `Λ` in shifted bar conventions):
`b2` vanishes on all graded `(1, 1)`-shuffles `a ⊗ b + (-1)^(|a||b|) b ⊗ a` of homogeneous elements
in `sΛ`. -/
def IsCInftyAlg2 (A : ShiftedAlg) : Prop :=
  ∀ {p q : Nat} {a b : A.Carrier}, A.IsHomog p a → A.IsHomog q b →
    A.add (A.b2 a b) (A.smul (koszulSign p q) (A.b2 b a)) = A.zero

/-- A right `A_∞`-module over a shifted algebra `A` (arities 1, 2, 3), with structure maps
`b1 : sM → sM`, `b2 : sM → sΛ → sM`, `b3 : sM → sΛ → sΛ → sM` satisfying the Stasheff `n = 1, 2, 3`
equations `(b^M)² = 0`. -/
structure AInftyMod3 (A : ShiftedAlg) extends GradedZMod where
  b1 : Carrier → Carrier
  b2 : Carrier → A.Carrier → Carrier
  b3 : Carrier → A.Carrier → A.Carrier → Carrier
  b1_add : ∀ x y, b1 (add x y) = add (b1 x) (b1 y)
  b1_smul : ∀ k x, b1 (smul k x) = smul k (b1 x)
  b2_add_right : ∀ x a b, b2 x (A.add a b) = add (b2 x a) (b2 x b)
  b2_smul_right : ∀ x k a, b2 x (A.smul k a) = smul k (b2 x a)
  b2_zero_right : ∀ x, b2 x A.zero = zero
  stasheff1 : ∀ x, b1 (b1 x) = zero
  stasheff2 : ∀ x a, add (b1 (b2 x a)) (b2 (b1 x) a) = zero
  stasheff3 : ∀ {r : Nat} {x : Carrier}, IsHomog r x → ∀ a b : A.Carrier,
    add (add (b1 (b3 x a b)) (b3 (b1 x) a b))
        (add (b2 (b2 x a) b) (smul (koszulSign r 1) (b2 x (A.b2 a b)))) = zero

/-- The `(1, 1)`-shuffle evaluation of `b3^M` on homogeneous shifted algebra inputs `(a, b)` of
degrees `(p, q)`: `b3(x, a, b) + (-1)^(p*q) · b3(x, b, a)`. -/
def sh11Mod {A : ShiftedAlg} (M : AInftyMod3 A) (p q : Nat)
    (x : M.Carrier) (a b : A.Carrier) : M.Carrier :=
  M.add (M.b3 x a b) (M.smul (koszulSign p q) (M.b3 x b a))

/-- The `(1, 2)`-shuffle evaluation of any trilinear map `f : sΛ³ → M` on homogeneous shifted inputs
`(a; b, c)` of degrees `(p; q, r)`. -/
def sh12Eval {A : ShiftedAlg} {M : ZModData} (f : A.Carrier → A.Carrier → A.Carrier → M.Carrier)
    (p q r : Nat) (a b c : A.Carrier) : M.Carrier :=
  M.add (M.add (f a b c) (M.smul (koszulSign p q) (f b a c)))
        (M.smul (koszulSign p (q + r)) (f b c a))

/-- The `(2, 1)`-shuffle evaluation of any trilinear map `f : sΛ³ → M` on homogeneous shifted inputs
`(a, b; c)` of degrees `(p, q; r)`. -/
def sh21Eval {A : ShiftedAlg} {M : ZModData} (f : A.Carrier → A.Carrier → A.Carrier → M.Carrier)
    (p q r : Nat) (a b c : A.Carrier) : M.Carrier :=
  M.add (M.add (f a b c) (M.smul (koszulSign q r) (f a c b)))
        (M.smul (koszulSign (p + q) r) (f c a b))

/-- The `C_∞`-module shuffle condition at arity 3: `b3^M` vanishes on all graded `(1, 1)`-shuffles
of homogeneous shifted algebra inputs. -/
def IsCInftyMod3 {A : ShiftedAlg} (M : AInftyMod3 A) : Prop :=
  ∀ {p q : Nat} {a b : A.Carrier}, A.IsHomog p a → A.IsHomog q b →
    ∀ x : M.Carrier, sh11Mod M p q x a b = M.zero

/-- Carrier `ℤ⁴` of the exterior algebra `Λ_ℤ(e₁, e₂)` with basis `(1, e₁, e₂, e₁ ∧ e₂)`. -/
abbrev Ext2Carrier : Type := Int × Int × Int × Int

/-- Shifted homogeneity predicate on `sΛ_ℤ(e₁, e₂)`:
shifted degree 1 = span(1), shifted degree 2 = span(e₁, e₂), shifted degree 3 = span(e₁ ∧ e₂). -/
def ext2IsHomog : Nat → Ext2Carrier → Prop
  | 1, (_, c1, c2, c3) => c1 = 0 ∧ c2 = 0 ∧ c3 = 0
  | 2, (c0, _, _, c3) => c0 = 0 ∧ c3 = 0
  | 3, (c0, c1, c2, _) => c0 = 0 ∧ c1 = 0 ∧ c2 = 0
  | _, (c0, c1, c2, c3) => c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0

/-- Décalage bar multiplication `b₂(sa, sb) = (-1)^|a| s(a ∧ b)` on `sΛ_ℤ(e₁, e₂)`. -/
def ext2BarMul (x y : Ext2Carrier) : Ext2Carrier :=
  ( x.1 * y.1,
    x.1 * y.2.1 - x.2.1 * y.1,
    x.1 * y.2.2.1 - x.2.2.1 * y.1,
    x.1 * y.2.2.2 - x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1 )

/--
Main Theorem (MathOverflow 168078 — Shuffle Relations for `C_∞`-Modules over Graded-Commutative
and Exterior Algebras):

1. **Graded `(1, 2)`/`(2, 1)`-Shuffle Symmetry**:
   For any `ZModData M`, `ShiftedAlg A`, map `f : A³ → M`, and degrees `p, q, r`,
   `sh21Eval f q r p b c a = M.smul (koszulSign p (q + r)) (sh12Eval f p q r a b c)`.
2. **Stasheff–Shuffle Commutativity Theorem & Strict dg-Modules**:
   Over any graded-commutative `A` (`IsCInftyAlg2 A`) and any `AInftyMod3 A` module `M`:
   (a) for homogeneous `x` of shifted degree `r` and homogeneous `a, b` of shifted degrees `p, q`,
       `(b₂^M(b₂^M(x, a), b) + (-1)^(pq) b₂^M(b₂^M(x, b), a)) + b₁^M(sh11Mod M p q x a b) + sh11Mod M p q (b₁^M x) a b = 0`;
   (b) if `IsCInftyMod3 M`, then `b₂^M(b₂^M(x, a), b) + (-1)^(pq) b₂^M(b₂^M(x, b), a) = 0`;
   (c) if `∀ x a b, M.b3 x a b = M.zero` (strict dg-module), then `IsCInftyMod3 M`.
3. **Exterior Algebra `Λ_ℤ(e₁, e₂)` Realization & Strict Separation**:
   There exists a `ShiftedAlg` structure `A` on `Ext2Carrier` with `IsHomog = ext2IsHomog` and
   `b2 = ext2BarMul` such that:
   (a) `IsCInftyAlg2 A` (the exterior algebra is a `C_∞`-algebra);
   (b) there exists a non-strict `C_∞`-module `M₁ : AInftyMod3 A` with `IsCInftyMod3 M₁` and
       `∃ x a b, M₁.b3 x a b ≠ M₁.zero`;
   (c) there exists an `A_∞`-module `M₂ : AInftyMod3 A` with `¬ IsCInftyMod3 M₂`.
-/
theorem main :
    -- Part 1: Graded (1, 2) / (2, 1) shuffle symmetry
    (∀ (A : ShiftedAlg) (M : ZModData) (f : A.Carrier → A.Carrier → A.Carrier → M.Carrier)
      (p q r : Nat) (a b c : A.Carrier),
      sh21Eval (A := A) (M := M) f q r p b c a =
        M.smul (koszulSign p (q + r)) (sh12Eval (A := A) (M := M) f p q r a b c)) ∧
    -- Part 2: Stasheff-shuffle commutativity theorem & strict dg-modules
    (∀ (A : ShiftedAlg), IsCInftyAlg2 A → ∀ (M : AInftyMod3 A),
      (∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
        M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
        M.add (M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)))
              (M.add (M.b1 (sh11Mod M p q x a b)) (sh11Mod M p q (M.b1 x) a b)) = M.zero) ∧
      (IsCInftyMod3 M →
        ∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
          M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
          M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)) = M.zero) ∧
      ((∀ x a b, M.b3 x a b = M.zero) → IsCInftyMod3 M)) ∧
    -- Part 3: Explicit exterior algebra Λ_ℤ(e₁, e₂) realization, non-strict C_∞-module, and separation
    (∃ (A : ShiftedAlg) (hC : A.Carrier = Ext2Carrier),
      (∀ d x, A.IsHomog d x ↔ ext2IsHomog d (cast hC x)) ∧
      (∀ x y, cast hC (A.b2 x y) = ext2BarMul (cast hC x) (cast hC y)) ∧
      IsCInftyAlg2 A ∧
      (∃ M₁ : AInftyMod3 A, IsCInftyMod3 M₁ ∧ ∃ x a b, M₁.b3 x a b ≠ M₁.zero) ∧
      (∃ M₂ : AInftyMod3 A, ¬ IsCInftyMod3 M₂)) := by
  sorry

end OMA.S_mo_168078
