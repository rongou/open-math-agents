import Mathlib.Logic.Basic

/-!
# Algebraic Proof that a Line Bundle with a Connection on a Curve has Degree 0 (MO 407134)

Let `X` be a smooth projective curve over a field `k`, and let `L` be a line bundle on `X`
equipped with an algebraic connection `∇ : L → L ⊗_{O_X} Ω^1_{X/k}` (equivalently, a left
action of the sheaf of order-1 differential operators `D^{(0)}_X`, which on a curve is
automatically flat since `Ω^2_{X/k} = 0`).

We give a purely algebraic formalization of the residue-theorem proof and the exact
characteristic dichotomy:
1. **Universal residue identity (arbitrary characteristic)**: For any smooth projective curve
   `X` over any field `k` and any line bundle `L` on `X` with an algebraic connection, the
   canonical image of `deg(L)` in `k` vanishes: `intCast k (deg L) = 0`.
2. **Characteristic `0`**: If `char(k) = 0`, then `deg(L) = 0` in `Z`.
3. **Positive characteristic `p`**: If `char(k) = p > 0`, then `p ∣ deg(L)` in `Z`.
4. **Sharpness on `P^1_k` (counterexample in positive characteristic)**: For any field `k` and
   any integer `m ∈ Z`, the line bundle `O_{P^1}(m)` of degree `m` on `P^1_k` admits a global
   algebraic connection if and only if `intCast k m = 0`. In particular, when `char(k) = p > 0`,
   `O_{P^1}(p)` has degree `p ≠ 0` yet admits a global algebraic connection.
5. **Full Grothendieck `D_X`-action in positive characteristic**: If a line bundle `L` on `X`
   admits a Frobenius-descent tower (so `p^e ∣ deg(L)` for every `e ≥ 1`), then `deg(L) = 0`
   even in characteristic `p > 0`.
-/

namespace OMA.S_mo_407134

/-! ## 1. Fields, Integer Casts, and Characteristic -/

structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Natural-number cast `N → F`. -/
def fieldNatCast (F : FieldData) : Nat → F.Carrier
  | 0 => F.zero
  | n + 1 => F.add (fieldNatCast F n) F.one

/-- Integer cast `Z → F`. -/
def fieldIntCast (F : FieldData) : Int → F.Carrier
  | Int.ofNat n => fieldNatCast F n
  | Int.negSucc n => F.neg (fieldNatCast F (n + 1))

/-- Natural-number power `x^n` in a field `F`. -/
def fieldNatPow (F : FieldData) (x : F.Carrier) : Nat → F.Carrier
  | 0 => F.one
  | n + 1 => F.mul x (fieldNatPow F x n)

/-- Integer power `x^n` in a field `F` (with `x^{-(m+1)} = (x^{m+1})^{-1}`). -/
def fieldZPow (F : FieldData) (x : F.Carrier) : Int → F.Carrier
  | Int.ofNat n => fieldNatPow F x n
  | Int.negSucc n => F.inv (fieldNatPow F x (n + 1))

/-- Sum of a list of elements in a field `F`. -/
def fieldListSum (F : FieldData) : List F.Carrier → F.Carrier
  | [] => F.zero
  | x :: xs => F.add x (fieldListSum F xs)

/-- Sum of a list of integers. -/
def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

/-- A field `k` has characteristic `0` if `Z → k` is injective. -/
def hasCharZero (k : FieldData) : Prop :=
  ∀ m : Int, fieldIntCast k m = k.zero → m = 0

/-- A field `k` has characteristic `p > 0` if `ker(Z → k) = pZ`. -/
def hasCharPrime (k : FieldData) (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ m : Int, fieldIntCast k m = k.zero ↔ ((p : Int) ∣ m)

/-! ## 2. Smooth Projective Curves, Kähler Differentials, and Residues -/

/--
Algebraic data of a smooth projective curve `X` over a field `k`:
- function field `K` extending `k` via `embed : k → K`;
- `K`-vector space of rational 1-forms `Omega1 = Ω^1_{K/k}` with `k`-linear derivation `d : K → Omega1`;
- closed points `Point` with degrees `ptDeg P : Nat`, local uniformizers `uniformizer P : K`,
  local units predicate `isLocalUnit P : K → Prop`, regular 1-forms predicate
  `isRegularForm P : Omega1 → Prop`, and `k`-linear residue maps `res P : Omega1 → k` satisfying
  vanishing on regular forms, `res_P(t_P⁻¹ dt_P) = (deg P)_k`, and the Algebraic Residue Theorem.
-/
structure SmoothProjCurveData (k : FieldData) where
  K : FieldData
  embed : k.Carrier → K.Carrier
  embed_zero : embed k.zero = K.zero
  embed_one : embed k.one = K.one
  embed_add : ∀ a b, embed (k.add a b) = K.add (embed a) (embed b)
  embed_mul : ∀ a b, embed (k.mul a b) = K.mul (embed a) (embed b)
  -- Rational 1-forms Ω^1_{K/k} as a K-vector space
  Omega1 : Type
  Ωzero : Omega1
  Ωadd : Omega1 → Omega1 → Omega1
  Ωneg : Omega1 → Omega1
  smul : K.Carrier → Omega1 → Omega1
  Ωadd_assoc : ∀ ω₁ ω₂ ω₃, Ωadd (Ωadd ω₁ ω₂) ω₃ = Ωadd ω₁ (Ωadd ω₂ ω₃)
  Ωzero_add : ∀ ω, Ωadd Ωzero ω = ω
  Ωadd_comm : ∀ ω₁ ω₂, Ωadd ω₁ ω₂ = Ωadd ω₂ ω₁
  Ωneg_add : ∀ ω, Ωadd (Ωneg ω) ω = Ωzero
  smul_one : ∀ ω, smul K.one ω = ω
  smul_mul : ∀ a b ω, smul (K.mul a b) ω = smul a (smul b ω)
  smul_add : ∀ a ω₁ ω₂, smul a (Ωadd ω₁ ω₂) = Ωadd (smul a ω₁) (smul a ω₂)
  add_smul : ∀ a b ω, smul (K.add a b) ω = Ωadd (smul a ω) (smul b ω)
  -- Exterior derivative d : K → Ω^1_{K/k}
  d : K.Carrier → Omega1
  d_add : ∀ f g, d (K.add f g) = Ωadd (d f) (d g)
  d_mul : ∀ f g, d (K.mul f g) = Ωadd (smul f (d g)) (smul g (d f))
  d_one : d K.one = Ωzero
  -- Closed points, local structure, and residues
  Point : Type
  ptDeg : Point → Nat
  uniformizer : Point → K.Carrier
  uniformizer_ne_zero : ∀ P, uniformizer P ≠ K.zero
  isLocalUnit : Point → K.Carrier → Prop
  localUnit_ne_zero : ∀ P u, isLocalUnit P u → u ≠ K.zero
  isRegularForm : Point → Omega1 → Prop
  regular_dlog_unit : ∀ P u, isLocalUnit P u → isRegularForm P (smul (K.inv u) (d u))
  regular_add : ∀ P ω₁ ω₂, isRegularForm P ω₁ → isRegularForm P ω₂ → isRegularForm P (Ωadd ω₁ ω₂)
  res : Point → Omega1 → k.Carrier
  res_add : ∀ P ω₁ ω₂, res P (Ωadd ω₁ ω₂) = k.add (res P ω₁) (res P ω₂)
  res_smul_base : ∀ P c ω, res P (smul (embed c) ω) = k.mul c (res P ω)
  res_regular : ∀ P ω, isRegularForm P ω → res P ω = k.zero
  res_dlog_uniformizer : ∀ P,
    res P (smul (K.inv (uniformizer P)) (d (uniformizer P))) = fieldNatCast k (ptDeg P)
  residue_theorem : ∀ (ω : Omega1) (S : List Point),
    S.Nodup → (∀ P, P ∉ S → res P ω = k.zero) → fieldListSum k (S.map (res · ω)) = k.zero

/-! ## 3. Line Bundles with Algebraic Connections on `X` -/

/--
A line bundle `L` on `X` (represented by the divisor `∑_P order(P) [P]` of a nonzero rational
section `s`) equipped with an algebraic connection `∇ : L → L ⊗ Ω^1_{X/k}` (equivalently, a
left action of `D^{(0)}_X`), encoded by its rational connection 1-form `connForm` (`∇(s) = s ⊗ ω`)
which is regular in every local frame `e_P` (`s = u_P t_P^{order P} e_P`).
-/
structure LineBundleWithConnection {k : FieldData} (X : SmoothProjCurveData k) where
  order : X.Point → Int
  support : List X.Point
  support_nodup : support.Nodup
  order_zero_outside : ∀ P, P ∉ support → order P = 0
  connForm : X.Omega1
  local_regular : ∀ P : X.Point, ∃ (u : X.K.Carrier) (η : X.Omega1),
    X.isLocalUnit P u ∧ X.isRegularForm P η ∧
    let g := X.K.mul u (fieldZPow X.K (X.uniformizer P) (order P))
    X.Ωadd (X.smul (X.K.inv g) (X.d g)) η = connForm

/-- Degree `deg(L) = ∑_{P ∈ support} order(P) · deg(P) ∈ Z`. -/
def lineBundleDeg {k : FieldData} {X : SmoothProjCurveData k}
    (L : LineBundleWithConnection X) : Int :=
  intListSum (L.support.map (fun P => L.order P * (X.ptDeg P : Int)))

/-! ## 4. Explicit `P^1_k` Model for `O_{P^1}(m)` -/

/-- Coefficient of `x^j` (`j : Nat`) in a polynomial represented as a coefficient list. -/
def polyCoeff (k : FieldData) : List k.Carrier → Nat → k.Carrier
  | [], _ => k.zero
  | c :: _, 0 => c
  | _ :: cs, j + 1 => polyCoeff k cs j

/--
A global algebraic connection on `O_{P^1}(m)` over the standard two-chart affine cover
`U_0 = Spec k[x]`, `U_∞ = Spec k[y]` (`y = x^{-1}`, `dy = -x^{-2} dx`) with transition
function `e_∞ = x^m e_0`:
- `η_0 = f(x) dx` with `f ∈ k[x]` (`coeff0`);
- `η_∞ = g(y) dy = -g(x^{-1}) x^{-2} dx` with `g ∈ k[y]` (`coeffInf`);
- compatibility `-g(x^{-1}) x^{-2} = f(x) + m x^{-1}` in `k[x, x^{-1}]` on every Laurent
  exponent `e ∈ Z`.
-/
def hasP1Connection (k : FieldData) (m : Int) : Prop :=
  ∃ (f g : List k.Carrier), ∀ e : Int,
    (match e with
     | Int.ofNat _ => k.zero
     | Int.negSucc 0 => k.zero
     | Int.negSucc (j + 1) => k.neg (polyCoeff k g j)) =
    (match e with
     | Int.ofNat j => polyCoeff k f j
     | Int.negSucc 0 => fieldIntCast k m
     | Int.negSucc (_ + 1) => k.zero)

/-! ## 5. Main Theorem (MO 407134) -/

/--
**Algebraic proof that a line bundle with a connection on a smooth projective curve has degree `0`
in characteristic `0`, and `p ∣ deg(L)` (sharply) in characteristic `p > 0`.**

1. **Universal algebraic residue theorem**: Over any field `k`, for any smooth projective curve
   `X` and any line bundle `L` on `X` with an algebraic connection, `intCast k (deg L) = 0`.
2. **Characteristic `0`**: If `char(k) = 0`, then `deg(L) = 0`.
3. **Characteristic `p > 0`**: If `char(k) = p > 0`, then `(p : Z) ∣ deg(L)`.
4. **Sharpness on `P^1_k`**: For any field `k` and `m : Z`, `O_{P^1}(m)` admits a global algebraic
   connection if and only if `intCast k m = 0`; in particular, when `char(k) = p > 0`,
   `O_{P^1}(p)` has degree `p ≠ 0` and admits a global algebraic connection.
5. **Grothendieck `D_X`-module divisibility in characteristic `p > 0`**: If `p ≥ 2` and
   `(p^e : Z) ∣ deg(L)` for all `e : Nat`, then `deg(L) = 0`.
-/
theorem main :
    -- (1) Universal residue identity in arbitrary characteristic
    (∀ (k : FieldData) (X : SmoothProjCurveData k) (L : LineBundleWithConnection X),
      fieldIntCast k (lineBundleDeg L) = k.zero) ∧
    -- (2) Characteristic 0: deg(L) = 0
    (∀ (k : FieldData), hasCharZero k →
      ∀ (X : SmoothProjCurveData k) (L : LineBundleWithConnection X),
        lineBundleDeg L = 0) ∧
    -- (3) Characteristic p > 0: p ∣ deg(L)
    (∀ (k : FieldData) (p : Nat), hasCharPrime k p →
      ∀ (X : SmoothProjCurveData k) (L : LineBundleWithConnection X),
        ((p : Int) ∣ lineBundleDeg L)) ∧
    -- (4a) Exact P^1_k characterization: O_{P^1}(m) has a connection ↔ (m)_k = 0
    (∀ (k : FieldData) (m : Int),
      hasP1Connection k m ↔ fieldIntCast k m = k.zero) ∧
    -- (4b) Positive-characteristic counterexample: O_{P^1}(p) has degree p ≠ 0 and a connection
    (∀ (k : FieldData) (p : Nat), hasCharPrime k p →
      (p : Int) ≠ 0 ∧ hasP1Connection k (p : Int)) ∧
    -- (5) Full Grothendieck D_X-action (p^e-divisibility for all e) forces deg(L) = 0
    (∀ (p : Nat), 2 ≤ p → ∀ (d : Int), (∀ e : Nat, ((p ^ e : Nat) : Int) ∣ d) → d = 0) := by
  sorry

end OMA.S_mo_407134
