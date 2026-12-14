import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_430264

/-!
# MO 430264 — Non-existence of idempotent via evaluation of higher order cocycle on a tuple of idempotents

We formalize the algebraic theory of Hochschild 0-cocycles (traces) and higher cyclic 2-cocycles
evaluated on idempotents in unital associative algebras, group algebras of torsion-free groups,
and matrix algebras:

1. **Connes' Constancy & Invariance Theorem** (*Non-Commutative Geometry*, p. 21):
   For any cyclic 2-cocycle `τ` on a unital associative `ℚ`-algebra `(α, ops)`,
   - along any algebraic tangent vector `x` to a curve of idempotents at `e` (`e * e = e`,
     `e * x + x * e = x`), the directional derivative vanishes:
     `τ x e e = 0` and `τ x e e + τ e x e + τ e e x = 0`;
   - `τ e e e` is invariant under Murray–von Neumann equivalence (`a * b * a = a`, `b * a * b = b`
     implies `τ (a * b) (a * b) (a * b) = τ (b * a) (b * a) (b * a)`) and hence under similarity
     (`u * v = 1`, `v * u = 1` implies `τ (u * e * v) (u * e * v) (u * e * v) = τ e e e`);
   - if `τ` is normalized (`τ 1 a b = 0`), then `τ 0 0 0 = 0`, `τ 1 1 1 = 0`,
     `τ (1 - e) (1 - e) (1 - e) = -τ e e e`, and `τ e e e ≠ 0 → e ≠ 0 ∧ e ≠ 1`.

2. **Group-Cohomology Cyclic 2-Cocycles on Group Algebras**:
   For any group `G` and normalized group 2-cocycle `c : G → G → ℚ` (`c(g, g⁻¹) = 0`), the
   Connes–Moscovici basis cocycle `τ_c(g₀, g₁, g₂) = if g₀ g₁ g₂ = 1 then c(g₁, g₂) else 0`
   is cyclic, normalized, and satisfies the Hochschild 2-cocycle equation. We exhibit the
   torsion-free group `Γ = ℤ²` with its non-trivial normalized area 2-cocycle.

3. **Matrix Trace Extension `Tr₂`**:
   Extending any Hochschild 0-cocycle or (normalized) cyclic 2-cocycle from `A` to `M₂(A)`
   preserves the respective cocycle and normalization conditions.

4. **Trace vs. Cyclic 2-Cocycle Separation (Algebraic 2-Sphere & Bott Idempotent)**:
   On the algebraic 2-sphere `A = ℚ[u, v, w] / (u - u² - v w)` with its Kirillov–Kostant–Souriau
   Poisson bracket and invariant surface integral `∫`, the Bott idempotent
   `e_Bott = [[u, v], [w, 1 - u]] ∈ M₂(A)` and the trivial idempotent `e_triv = [[1, 0], [0, 0]]`
   have identical standard 0-cocycle trace (`1`), whereas the normalized cyclic 2-cocycle
   `Tr₂(τ_vol)` evaluates to `1` on `e_Bott` and `0` on `e_triv`, proving `e_Bott` is neither
   Murray–von Neumann equivalent nor similar to `e_triv` and is non-trivial (`≠ 0, ≠ 1`).
-/

/-! ### Part 1: Unital Associative ℚ-Algebras, Traces (0-Cocycles), and Cyclic 2-Cocycles -/

structure QAlgOps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  smul : Rat → α → α

structure IsQAlg {α : Type} (ops : QAlgOps α) : Prop where
  add_assoc : ∀ a b c, ops.add (ops.add a b) c = ops.add a (ops.add b c)
  add_comm : ∀ a b, ops.add a b = ops.add b a
  zero_add : ∀ a, ops.add ops.zero a = a
  add_neg : ∀ a, ops.add a (ops.neg a) = ops.zero
  mul_assoc : ∀ a b c, ops.mul (ops.mul a b) c = ops.mul a (ops.mul b c)
  one_mul : ∀ a, ops.mul ops.one a = a
  mul_one : ∀ a, ops.mul a ops.one = a
  left_distrib : ∀ a b c, ops.mul a (ops.add b c) = ops.add (ops.mul a b) (ops.mul a c)
  right_distrib : ∀ a b c, ops.mul (ops.add a b) c = ops.add (ops.mul a c) (ops.mul b c)
  smul_add : ∀ r a b, ops.smul r (ops.add a b) = ops.add (ops.smul r a) (ops.smul r b)
  add_smul : ∀ r s a, ops.smul (r + s) a = ops.add (ops.smul r a) (ops.smul s a)
  mul_smul : ∀ r s a, ops.smul (r * s) a = ops.smul r (ops.smul s a)
  one_smul : ∀ a, ops.smul 1 a = a
  smul_mul_left : ∀ r a b, ops.mul (ops.smul r a) b = ops.smul r (ops.mul a b)
  smul_mul_right : ∀ r a b, ops.mul a (ops.smul r b) = ops.smul r (ops.mul a b)

def IsIdempotent {α : Type} (ops : QAlgOps α) (e : α) : Prop :=
  ops.mul e e = e

def IsHochschild0Cocycle {α : Type} (ops : QAlgOps α) (τ : α → Rat) : Prop :=
  (∀ a b, τ (ops.add a b) = τ a + τ b) ∧
  (∀ r a, τ (ops.smul r a) = r * τ a) ∧
  (∀ a b, τ (ops.mul a b) - τ (ops.mul b a) = 0)

def hochschildB2 {α : Type} (ops : QAlgOps α) (τ : α → α → α → Rat)
    (a b c d : α) : Rat :=
  τ (ops.mul a b) c d - τ a (ops.mul b c) d + τ a b (ops.mul c d) - τ (ops.mul d a) b c

def IsCyclic2Cocycle {α : Type} (ops : QAlgOps α) (τ : α → α → α → Rat) : Prop :=
  (∀ a₁ a₂ b c, τ (ops.add a₁ a₂) b c = τ a₁ b c + τ a₂ b c) ∧
  (∀ r a b c, τ (ops.smul r a) b c = r * τ a b c) ∧
  (∀ a b₁ b₂ c, τ a (ops.add b₁ b₂) c = τ a b₁ c + τ a b₂ c) ∧
  (∀ r a b c, τ a (ops.smul r b) c = r * τ a b c) ∧
  (∀ a b c₁ c₂, τ a b (ops.add c₁ c₂) = τ a b c₁ + τ a b c₂) ∧
  (∀ r a b c, τ a b (ops.smul r c) = r * τ a b c) ∧
  (∀ a b c, τ a b c = τ c a b) ∧
  (∀ a b c d, hochschildB2 ops τ a b c d = 0)

def IsNormalized2Cocycle {α : Type} (ops : QAlgOps α) (τ : α → α → α → Rat) : Prop :=
  ∀ a b, τ ops.one a b = 0

/-! ### Part 2: Groups, Normalized Group 2-Cocycles, and Torsion-Free ℤ² -/

structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

def grpPow (G : Grp) (g : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul g (grpPow G g n)

def IsTorsionFree (G : Grp) : Prop :=
  ∀ g : G.Carrier, ∀ n : Nat, n ≠ 0 → grpPow G g n = G.one → g = G.one

def IsNormalizedGroup2Cocycle (G : Grp) (c : G.Carrier → G.Carrier → Rat) : Prop :=
  (∀ g₁ g₂ g₃, c g₁ g₂ + c (G.mul g₁ g₂) g₃ = c g₁ (G.mul g₂ g₃) + c g₂ g₃) ∧
  (∀ g, c g (G.inv g) = 0)

def groupCyclic2Cocycle (G : Grp) (eqDec : DecidableEq G.Carrier)
    (c : G.Carrier → G.Carrier → Rat) (g₀ g₁ g₂ : G.Carrier) : Rat :=
  @ite _ (G.mul (G.mul g₀ g₁) g₂ = G.one) (eqDec _ _) (c g₁ g₂) 0

def z2Grp : Grp where
  Carrier := Int × Int
  one := (0, 0)
  mul := fun p q => (p.1 + q.1, p.2 + q.2)
  inv := fun p => (-p.1, -p.2)
  mul_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  mul_one := fun a => Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  mul_left_inv := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  mul_right_inv := fun a => Prod.ext (Int.add_right_neg a.1) (Int.add_right_neg a.2)

def z2AreaCocycle (p q : Int × Int) : Rat :=
  ((p.1 * q.2 - p.2 * q.1 : Int) : Rat)

/-! ### Part 3: 2×2 Matrix Algebras and Trace Extensions of Cocycles -/

structure Mat2 (α : Type) where
  a00 : α
  a01 : α
  a10 : α
  a11 : α

def mat2Entry {α : Type} (X : Mat2 α) (i j : Bool) : α :=
  match i, j with
  | false, false => X.a00
  | false, true => X.a01
  | true, false => X.a10
  | true, true => X.a11

def mat2Ops {α : Type} (ops : QAlgOps α) : QAlgOps (Mat2 α) where
  zero := ⟨ops.zero, ops.zero, ops.zero, ops.zero⟩
  one := ⟨ops.one, ops.zero, ops.zero, ops.one⟩
  add := fun X Y => ⟨ops.add X.a00 Y.a00, ops.add X.a01 Y.a01, ops.add X.a10 Y.a10, ops.add X.a11 Y.a11⟩
  neg := fun X => ⟨ops.neg X.a00, ops.neg X.a01, ops.neg X.a10, ops.neg X.a11⟩
  smul := fun r X => ⟨ops.smul r X.a00, ops.smul r X.a01, ops.smul r X.a10, ops.smul r X.a11⟩
  mul := fun X Y =>
    ⟨ops.add (ops.mul X.a00 Y.a00) (ops.mul X.a01 Y.a10),
     ops.add (ops.mul X.a00 Y.a01) (ops.mul X.a01 Y.a11),
     ops.add (ops.mul X.a10 Y.a00) (ops.mul X.a11 Y.a10),
     ops.add (ops.mul X.a10 Y.a01) (ops.mul X.a11 Y.a11)⟩

def mat2Trace0 {α : Type} (τ₀ : α → Rat) (X : Mat2 α) : Rat :=
  τ₀ X.a00 + τ₀ X.a11

def sumBool (f : Bool → Rat) : Rat :=
  f false + f true

def mat2Cyclic2 {α : Type} (τ : α → α → α → Rat) (X Y Z : Mat2 α) : Rat :=
  sumBool fun i => sumBool fun j => sumBool fun k =>
    τ (mat2Entry X i j) (mat2Entry Y j k) (mat2Entry Z k i)

/-! ### Part 4: Algebraic 2-Sphere ℚ[u,v,w]/(u - u² - v w) and Bott Idempotent -/

def sumRat : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | n + 1, f => sumRat n f + f (n + 1)

def trimRat : List Rat → List Rat
  | [] => []
  | a :: rest =>
      let t := trimRat rest
      if t.isEmpty && a == 0 then [] else a :: t

structure QPoly where
  coeffs : List Rat
  trimmed : trimRat coeffs = coeffs

def polyCoeff (p : QPoly) (n : Nat) : Rat :=
  (p.coeffs[n]?).getD 0

def polyOfFn (d : Nat) (f : Nat → Rat) : QPoly :=
  let raw := (List.range (d + 1)).map f
  ⟨trimRat raw, by
    induction raw with
    | nil => rfl
    | cons a rest ih =>
        dsimp only [trimRat]
        cases h : (trimRat rest).isEmpty && (a == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, trimRat, ih, h]
        · simp only [↓reduceIte, trimRat]⟩

def polyZero : QPoly := ⟨[], rfl⟩
def polyOne : QPoly := polyOfFn 0 (fun _ => 1)
def polyU : QPoly := polyOfFn 1 (fun n => if n = 1 then 1 else 0)
def polyCas : QPoly := polyOfFn 2 (fun n => if n = 1 then 1 else if n = 2 then -1 else 0)
def polyTwoUMinus1 : QPoly := polyOfFn 1 (fun n => if n = 0 then -1 else if n = 1 then 2 else 0)

def polyAdd (p q : QPoly) : QPoly :=
  polyOfFn (max p.coeffs.length q.coeffs.length) (fun n => polyCoeff p n + polyCoeff q n)

def polyNeg (p : QPoly) : QPoly :=
  polyOfFn p.coeffs.length (fun n => -polyCoeff p n)

def polySmul (r : Rat) (p : QPoly) : QPoly :=
  polyOfFn p.coeffs.length (fun n => r * polyCoeff p n)

def polyMul (p q : QPoly) : QPoly :=
  polyOfFn (p.coeffs.length + q.coeffs.length)
    (fun n => sumRat n (fun i => polyCoeff p i * polyCoeff q (n - i)))

def polyPow (p : QPoly) : Nat → QPoly
  | 0 => polyOne
  | n + 1 => polyMul p (polyPow p n)

def polyDeriv (p : QPoly) : QPoly :=
  polyOfFn p.coeffs.length (fun n => (((n + 1 : Nat) : Int) : Rat) * polyCoeff p (n + 1))

def polyInt01 (p : QPoly) : Rat :=
  sumRat p.coeffs.length (fun n => polyCoeff p n / (((n + 1 : Nat) : Int) : Rat))

def trimPolyList : List QPoly → List QPoly
  | [] => []
  | a :: rest =>
      let t := trimPolyList rest
      if t.isEmpty && a.coeffs.isEmpty then [] else a :: t

structure SphereElem where
  neg : List QPoly
  zero : QPoly
  pos : List QPoly
  neg_trimmed : trimPolyList neg = neg
  pos_trimmed : trimPolyList pos = pos

def sphereCoeff (f : SphereElem) (k : Int) : QPoly :=
  match k with
  | Int.ofNat 0 => f.zero
  | Int.ofNat (i + 1) => (f.pos[i]?).getD polyZero
  | Int.negSucc i => (f.neg[i]?).getD polyZero

def sphereBound (f : SphereElem) : Nat :=
  max f.neg.length f.pos.length

def sphereOfFn (B : Nat) (h : Int → QPoly) : SphereElem :=
  let rawNeg := (List.range B).map (fun i => h (Int.negSucc i))
  let rawPos := (List.range B).map (fun i => h (Int.ofNat (i + 1)))
  ⟨trimPolyList rawNeg, h 0, trimPolyList rawPos,
   by
     induction rawNeg with
     | nil => rfl
     | cons a rest ih =>
         dsimp only [trimPolyList]
         cases hc : (trimPolyList rest).isEmpty && a.coeffs.isEmpty
         · simp only [Bool.false_eq_true, ↓reduceIte, trimPolyList, ih, hc]
         · simp only [↓reduceIte, trimPolyList],
   by
     induction rawPos with
     | nil => rfl
     | cons a rest ih =>
         dsimp only [trimPolyList]
         cases hc : (trimPolyList rest).isEmpty && a.coeffs.isEmpty
         · simp only [Bool.false_eq_true, ↓reduceIte, trimPolyList, ih, hc]
         · simp only [↓reduceIte, trimPolyList]⟩

def sphereZero : SphereElem := ⟨[], polyZero, [], rfl, rfl⟩
def sphereOne : SphereElem := ⟨[], polyOne, [], rfl, rfl⟩
def sphereU : SphereElem := ⟨[], polyU, [], rfl, rfl⟩
def sphereV : SphereElem := sphereOfFn 1 (fun k => if k = 1 then polyOne else polyZero)
def sphereW : SphereElem := sphereOfFn 1 (fun k => if k = -1 then polyOne else polyZero)

def sphereAdd (f g : SphereElem) : SphereElem :=
  sphereOfFn (max (sphereBound f) (sphereBound g))
    (fun k => polyAdd (sphereCoeff f k) (sphereCoeff g k))

def sphereNeg (f : SphereElem) : SphereElem :=
  sphereOfFn (sphereBound f) (fun k => polyNeg (sphereCoeff f k))

def sphereSmul (r : Rat) (f : SphereElem) : SphereElem :=
  sphereOfFn (sphereBound f) (fun k => polySmul r (sphereCoeff f k))

def casExp (k l : Int) : Nat :=
  (k.natAbs + l.natAbs - (k + l).natAbs) / 2

def sumPolyRange (B : Nat) (f : Int → QPoly) : QPoly :=
  let rec go (idx : Nat) : QPoly :=
    match idx with
    | 0 => f (-(B : Int))
    | n + 1 => polyAdd (go n) (f ((n + 1 : Int) - (B : Int)))
  go (2 * B)

def sphereMul (f g : SphereElem) : SphereElem :=
  let Bf := sphereBound f
  let Bg := sphereBound g
  sphereOfFn (Bf + Bg) (fun r =>
    sumPolyRange Bf (fun k =>
      polyMul (polyMul (sphereCoeff f k) (sphereCoeff g (r - k)))
        (polyPow polyCas (casExp k (r - k)))))

def sphereOps : QAlgOps SphereElem where
  zero := sphereZero
  one := sphereOne
  add := sphereAdd
  neg := sphereNeg
  mul := sphereMul
  smul := sphereSmul

def poissonSign (k l : Int) : Rat :=
  if k > 0 && l < 0 then ((-k * l : Int) : Rat)
  else if k < 0 && l > 0 then ((k * l : Int) : Rat)
  else 0

def spherePoissonTerm (p q : QPoly) (k l : Int) : QPoly :=
  let m := casExp k l
  let t1 := polyMul
    (polyAdd (polySmul (l : Rat) (polyMul (polyDeriv p) q))
      (polyNeg (polySmul (k : Rat) (polyMul p (polyDeriv q)))))
    (polyPow polyCas m)
  let t2 :=
    if m = 0 then polyZero
    else polySmul (poissonSign k l)
      (polyMul (polyMul p q) (polyMul (polyPow polyCas (m - 1)) polyTwoUMinus1))
  polyAdd t1 t2

def spherePoisson (f g : SphereElem) : SphereElem :=
  let Bf := sphereBound f
  let Bg := sphereBound g
  sphereOfFn (Bf + Bg) (fun r =>
    sumPolyRange Bf (fun k =>
      spherePoissonTerm (sphereCoeff f k) (sphereCoeff g (r - k)) k (r - k)))

def sphereTrace0 (f : SphereElem) : Rat :=
  polyInt01 f.zero

def sphereCyclic2 (f g h : SphereElem) : Rat :=
  sphereTrace0 (sphereMul f (spherePoisson g h))

def bottIdem : Mat2 SphereElem :=
  ⟨sphereU, sphereV, sphereW, sphereAdd sphereOne (sphereNeg sphereU)⟩

def trivIdem : Mat2 SphereElem :=
  ⟨sphereOne, sphereZero, sphereZero, sphereZero⟩

/-- Main theorem for MO 430264: Connes' constancy and K₀-invariance for cyclic 2-cocycles,
group-cohomology cyclic 2-cocycles on group algebras (including torsion-free ℤ²), matrix trace
extensions, and exact separation of the Bott idempotent from the trivial idempotent on the
algebraic 2-sphere where the standard 0-cocycle trace fails. -/
theorem main :
    -- Part 1: Connes' p. 21 curve constancy, Murray–von Neumann / similarity invariance,
    -- and normalized trivial-idempotent obstruction for arbitrary cyclic 2-cocycles
    ((∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ →
        ∀ (e x : α), IsIdempotent ops e →
          ops.add (ops.mul e x) (ops.mul x e) = x →
          τ x e e = 0 ∧ τ x e e + τ e x e + τ e e x = 0) ∧
     (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ →
        ∀ (a b : α),
          ops.mul (ops.mul a b) a = a → ops.mul (ops.mul b a) b = b →
          τ (ops.mul a b) (ops.mul a b) (ops.mul a b) =
          τ (ops.mul b a) (ops.mul b a) (ops.mul b a)) ∧
     (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ →
        ∀ (e u v : α), IsIdempotent ops e →
          ops.mul u v = ops.one → ops.mul v u = ops.one →
          τ (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) =
          τ e e e) ∧
     (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
        ∀ (τ : α → α → α → Rat), IsCyclic2Cocycle ops τ → IsNormalized2Cocycle ops τ →
        τ ops.zero ops.zero ops.zero = 0 ∧
        τ ops.one ops.one ops.one = 0 ∧
        (∀ e, IsIdempotent ops e →
          τ (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) =
          -τ e e e) ∧
        (∀ e, IsIdempotent ops e → τ e e e ≠ 0 → e ≠ ops.zero ∧ e ≠ ops.one))) ∧
    -- Part 2: Connes–Moscovici group-cohomology cyclic 2-cocycles on group algebras & torsion-free ℤ²
    ((∀ (G : Grp) (eqDec : DecidableEq G.Carrier) (c : G.Carrier → G.Carrier → Rat),
        IsNormalizedGroup2Cocycle G c →
        (∀ g₀ g₁ g₂, groupCyclic2Cocycle G eqDec c g₀ g₁ g₂ =
          groupCyclic2Cocycle G eqDec c g₂ g₀ g₁) ∧
        (∀ g₀ g₁ g₂ g₃,
          groupCyclic2Cocycle G eqDec c (G.mul g₀ g₁) g₂ g₃ -
          groupCyclic2Cocycle G eqDec c g₀ (G.mul g₁ g₂) g₃ +
          groupCyclic2Cocycle G eqDec c g₀ g₁ (G.mul g₂ g₃) -
          groupCyclic2Cocycle G eqDec c (G.mul g₃ g₀) g₁ g₂ = 0) ∧
        (∀ g₁ g₂, groupCyclic2Cocycle G eqDec c G.one g₁ g₂ = 0)) ∧
     IsTorsionFree z2Grp ∧
     IsNormalizedGroup2Cocycle z2Grp z2AreaCocycle ∧
     z2AreaCocycle (1, 0) (0, 1) = 1) ∧
    -- Part 3: 2×2 matrix algebra structure & cocycle trace extensions
    (∀ {α : Type} (ops : QAlgOps α), IsQAlg ops →
      IsQAlg (mat2Ops ops) ∧
      (∀ τ₀, IsHochschild0Cocycle ops τ₀ → IsHochschild0Cocycle (mat2Ops ops) (mat2Trace0 τ₀)) ∧
      (∀ τ, IsCyclic2Cocycle ops τ → IsCyclic2Cocycle (mat2Ops ops) (mat2Cyclic2 τ)) ∧
      (∀ τ, IsCyclic2Cocycle ops τ → IsNormalized2Cocycle ops τ → IsNormalized2Cocycle (mat2Ops ops) (mat2Cyclic2 τ))) ∧
    -- Part 4: Algebraic 2-sphere witness — standard trace fails to separate bottIdem from trivIdem,
    -- while the normalized cyclic 2-cocycle Tr₂(τ_vol) separates them and proves non-equivalence
    (IsQAlg sphereOps ∧
      IsHochschild0Cocycle sphereOps sphereTrace0 ∧
      IsCyclic2Cocycle sphereOps sphereCyclic2 ∧
      IsNormalized2Cocycle sphereOps sphereCyclic2 ∧
      IsIdempotent (mat2Ops sphereOps) bottIdem ∧
      IsIdempotent (mat2Ops sphereOps) trivIdem ∧
      mat2Trace0 sphereTrace0 bottIdem = 1 ∧
      mat2Trace0 sphereTrace0 trivIdem = 1 ∧
      mat2Cyclic2 sphereCyclic2 bottIdem bottIdem bottIdem = 1 ∧
      mat2Cyclic2 sphereCyclic2 trivIdem trivIdem trivIdem = 0 ∧
      bottIdem ≠ (mat2Ops sphereOps).zero ∧
      bottIdem ≠ (mat2Ops sphereOps).one ∧
      (¬ ∃ a b : Mat2 SphereElem,
        (mat2Ops sphereOps).mul ((mat2Ops sphereOps).mul a b) a = a ∧
        (mat2Ops sphereOps).mul ((mat2Ops sphereOps).mul b a) b = b ∧
        (mat2Ops sphereOps).mul a b = bottIdem ∧
        (mat2Ops sphereOps).mul b a = trivIdem)) := by
  sorry

end OMA.S_mo_430264
