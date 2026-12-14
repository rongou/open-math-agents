import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# Arithmetic Derivatives and Non-Commutative Generalizations (`mo-457109`)

MathOverflow 457109 asks:
1. For arithmetic derivatives on $\mathbb{N}$ defined by the Leibniz rule $(ab)' = ab' + a'b$,
   values at $0$ and $1$ are forced to be $0$ and any assignment on primes extends uniquely.
2. When we weaken commutativity of $+$ and $\times$ (to non-commutative rings, monoids, or
   near-rings), what happens to the product rule, left vs. right derivations, and why do
   additive derivations on near-rings exclude arithmetic derivatives on $\mathbb{N}$ (Edit 2)?

We formalize the complete mathematical picture in three parts:
1. **Arithmetic derivatives on $\mathbb{N}$**: `IsArithDeriv d` forces `d 0 = 0` and `d 1 = 0`,
   every prime assignment `f : ℕ → ℕ` extends uniquely to an arithmetic derivative `d`, and
   any additive `IsArithDeriv d` vanishes identically (`∀ n, d n = 0`), proving that nontrivial
   arithmetic derivatives (such as `d p = 1` for primes `p`) cannot be additive.
2. **Non-commutative rings: $(1,1)$-derivations vs. left/right derivations**: On any `CommRing R`,
   ordinary derivations (`D (a * b) = a * D b + D a * b`), left derivations
   (`D (a * b) = a * D b + b * D a`), and right derivations (`D (a * b) = D a * b + D b * a`)
   all coincide; on any `Ring R`, all three force `D 1 = 0` and `D 0 = 0`; over the
   non-commutative ring $M_2(\mathbb{Z})$, the inner derivation $\mathrm{ad}_{E_{11}}(X) =
   E_{11} X - X E_{11}$ is an additive $(1,1)$-derivation that is neither a left derivation nor
   a right derivation.
3. **Near-rings and the Edit 2 obstruction**: On any `LeftNearRing N` (without assuming
   commutativity of `+`, commutativity of `*`, or right-distributivity), any Leibniz map
   satisfies `D 1 = 0` and `D 0 = 0`, and any additive Leibniz map vanishes on all integer/natural
   multiples of $1$ (`D (natCast N n) = 0`), explaining why additive near-ring derivations
   exclude arithmetic derivatives on $\mathbb{N}$.
-/

namespace OMA.S_mo_457109

universe u

/-! ## 1. Arithmetic Derivatives on ℕ -/

/-- An arithmetic derivative on `ℕ` is a function satisfying the Leibniz product rule. -/
def IsArithDeriv (d : Nat → Nat) : Prop :=
  ∀ a b : Nat, d (a * b) = a * d b + d a * b

/-! ## 2. Derivations on Non-Commutative Rings -/

/-- A $(1,1)$-derivation (Leibniz derivation) on a ring `R`. -/
def IsRingDeriv {R : Type u} [Ring R] (D : R → R) : Prop :=
  ∀ a b : R, D (a * b) = a * D b + D a * b

/-- A left derivation on a ring `R`: $D(ab) = a D(b) + b D(a)$. -/
def IsLeftDeriv {R : Type u} [Ring R] (D : R → R) : Prop :=
  ∀ a b : R, D (a * b) = a * D b + b * D a

/-- A right derivation on a ring `R`: $D(ab) = D(a) b + D(b) a$. -/
def IsRightDeriv {R : Type u} [Ring R] (D : R → R) : Prop :=
  ∀ a b : R, D (a * b) = D a * b + D b * a

/-- Explicit $2 \times 2$ integer matrices as a concrete non-commutative ring witness. -/
structure Mat2Z where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

instance instRingMat2Z : Ring Mat2Z :=
  let mZero : Mat2Z := ⟨0, 0, 0, 0⟩
  let mOne : Mat2Z := ⟨1, 0, 0, 1⟩
  let mAdd (x y : Mat2Z) : Mat2Z :=
    ⟨x.a11 + y.a11, x.a12 + y.a12, x.a21 + y.a21, x.a22 + y.a22⟩
  let mNeg (x : Mat2Z) : Mat2Z := ⟨-x.a11, -x.a12, -x.a21, -x.a22⟩
  let mMul (x y : Mat2Z) : Mat2Z :=
    ⟨x.a11 * y.a11 + x.a12 * y.a21, x.a11 * y.a12 + x.a12 * y.a22,
     x.a21 * y.a11 + x.a22 * y.a21, x.a21 * y.a12 + x.a22 * y.a22⟩
  let mNsmul (n : Nat) (x : Mat2Z) : Mat2Z :=
    ⟨n * x.a11, n * x.a12, n * x.a21, n * x.a22⟩
  let mZsmul (z : Int) (x : Mat2Z) : Mat2Z :=
    ⟨z * x.a11, z * x.a12, z * x.a21, z * x.a22⟩
  { zero := mZero
    one := mOne
    add := mAdd
    neg := mNeg
    mul := mMul
    add_assoc := fun x y z => by
      cases x; cases y; cases z
      show mAdd (mAdd _ _) _ = mAdd _ (mAdd _ _)
      dsimp only [mAdd]; congr 1 <;> exact Int.add_assoc _ _ _
    zero_add := fun x => by
      cases x; show mAdd mZero _ = _; dsimp only [mAdd, mZero]
      congr 1 <;> exact Int.zero_add _
    add_zero := fun x => by
      cases x; show mAdd _ mZero = _; dsimp only [mAdd, mZero]
      congr 1 <;> exact Int.add_zero _
    add_comm := fun x y => by
      cases x; cases y; show mAdd _ _ = mAdd _ _; dsimp only [mAdd]
      congr 1 <;> exact Int.add_comm _ _
    neg_add_cancel := fun x => by
      cases x; show mAdd (mNeg _) _ = mZero; dsimp only [mAdd, mNeg, mZero]
      congr 1 <;> exact Int.add_left_neg _
    nsmul := mNsmul
    nsmul_zero := fun x => by
      cases x; show mNsmul 0 _ = mZero; dsimp only [mNsmul, mZero]
      congr 1 <;> exact Int.zero_mul _
    nsmul_succ := fun n x => by
      cases x; show mNsmul (n + 1) _ = mAdd (mNsmul n _) _; dsimp only [mNsmul, mAdd]
      congr 1 <;> exact ((Int.add_mul (n : Int) 1 _).trans (by rw [Int.one_mul])).trans rfl
    zsmul := mZsmul
    zsmul_zero' := fun x => by
      cases x; show mZsmul 0 _ = mZero; dsimp only [mZsmul, mZero]
      congr 1 <;> exact Int.zero_mul _
    zsmul_succ' := fun n x => by
      cases x; show mZsmul (Int.ofNat (n + 1)) _ = mAdd (mZsmul (Int.ofNat n) _) _
      dsimp only [mZsmul, mAdd]
      congr 1 <;> exact (Int.add_mul (Int.ofNat n) 1 _).trans (by rw [Int.one_mul])
    zsmul_neg' := fun n x => by
      cases x; show mZsmul (Int.negSucc n) _ = mNeg (mZsmul (↑(n + 1)) _)
      dsimp only [mZsmul, mNeg]
      congr 1 <;> exact Int.negSucc_eq n ▸ Int.neg_mul (↑(n + 1) : Int) _
    mul_assoc := fun x y z => by
      cases x; cases y; cases z
      show mMul (mMul _ _) _ = mMul _ (mMul _ _)
      dsimp only [mMul]
      congr 1 <;> (simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
    one_mul := fun x => by
      cases x; show mMul mOne _ = _; dsimp only [mMul, mOne]
      congr 1 <;> simp [Int.zero_mul]
    mul_one := fun x => by
      cases x; show mMul _ mOne = _; dsimp only [mMul, mOne]
      congr 1 <;> simp [Int.mul_zero]
    zero_mul := fun x => by
      cases x; show mMul mZero _ = mZero; dsimp only [mMul, mZero]
      congr 1 <;> simp [Int.zero_mul]
    mul_zero := fun x => by
      cases x; show mMul _ mZero = mZero; dsimp only [mMul, mZero]
      congr 1 <;> simp [Int.mul_zero]
    left_distrib := fun x y z => by
      cases x; cases y; cases z
      show mMul _ (mAdd _ _) = mAdd (mMul _ _) (mMul _ _)
      dsimp only [mMul, mAdd]
      congr 1 <;> (simp only [Int.mul_add]; omega)
    right_distrib := fun x y z => by
      cases x; cases y; cases z
      show mMul (mAdd _ _) _ = mAdd (mMul _ _) (mMul _ _)
      dsimp only [mMul, mAdd]
      congr 1 <;> (simp only [Int.add_mul]; omega) }

/-! ## 3. Left Near-Rings (Non-Commutative Addition & Multiplication) -/

/-- A left near-ring (zero-symmetric): `(N, +, 0)` is a (possibly non-abelian) group,
`(N, *, 1)` is a (possibly non-commutative) monoid, and multiplication distributes on the left. -/
structure LeftNearRing where
  Carrier : Type u
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  one : Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero

/-- Natural multiple of $1$ in a left near-ring. -/
def nearNatCast (N : LeftNearRing.{u}) : Nat → N.Carrier
  | 0 => N.zero
  | n + 1 => N.add (nearNatCast N n) N.one

/-- A Leibniz derivation on a left near-ring `N`: `D (a * b) = a * D b + D a * b`. -/
def IsNearRingLeibniz (N : LeftNearRing.{u}) (D : N.Carrier → N.Carrier) : Prop :=
  ∀ a b : N.Carrier, D (N.mul a b) = N.add (N.mul a (D b)) (N.mul (D a) b)

/-! ## 4. Main Theorem -/

/-- Complete formalization of MathOverflow 457109:
1. **Arithmetic derivatives on $\mathbb{N}$**:
   - Every `IsArithDeriv d` satisfies `d 0 = 0` and `d 1 = 0`.
   - Every prime assignment `f : ℕ → ℕ` extends uniquely to `IsArithDeriv d` with `d p = f p`
     for all primes `p`.
   - Any additive `IsArithDeriv d` vanishes identically (`∀ n, d n = 0`), so no nontrivial
     arithmetic derivative is additive.
2. **Non-commutative rings vs. commutative rings**:
   - On any ring `R`, `IsRingDeriv D`, `IsLeftDeriv D`, and `IsRightDeriv D` all force
     `D 1 = 0` and `D 0 = 0`.
   - On any `CommRing R`, `IsRingDeriv D ↔ IsLeftDeriv D` and `IsRingDeriv D ↔ IsRightDeriv D`.
   - Over $M_2(\mathbb{Z})$, there exists an additive `IsRingDeriv D` that is neither a left
     derivation nor a right derivation.
3. **Near-rings and the Edit 2 obstruction**:
   - On any `LeftNearRing N`, every `IsNearRingLeibniz N D` forces `D N.one = N.zero` and
     `D N.zero = N.zero`.
   - If `D` is also additive (`∀ a b, D (N.add a b) = N.add (D a) (D b)`), then
     `D (nearNatCast N n) = N.zero` for every `n : ℕ`. -/
theorem main :
    (∀ d : Nat → Nat, IsArithDeriv d → d 0 = 0 ∧ d 1 = 0) ∧
    (∀ f : Nat → Nat,
      ∃! d : Nat → Nat, IsArithDeriv d ∧ ∀ p : Nat, p.Prime → d p = f p) ∧
    (∀ d : Nat → Nat,
      IsArithDeriv d → (∀ a b, d (a + b) = d a + d b) → ∀ n : Nat, d n = 0) ∧
    (∀ (R : Type u) [Ring R] (D : R → R),
      (IsRingDeriv D → D 1 = 0 ∧ D 0 = 0) ∧
      (IsLeftDeriv D → D 1 = 0 ∧ D 0 = 0) ∧
      (IsRightDeriv D → D 1 = 0 ∧ D 0 = 0)) ∧
    (∀ (R : Type u) [CommRing R] (D : R → R),
      (IsRingDeriv D ↔ IsLeftDeriv D) ∧ (IsRingDeriv D ↔ IsRightDeriv D)) ∧
    (∃ D : Mat2Z → Mat2Z,
      IsRingDeriv D ∧
      (∀ x y : Mat2Z, D (x + y) = D x + D y) ∧
      ¬ IsLeftDeriv D ∧
      ¬ IsRightDeriv D) ∧
    (∀ (N : LeftNearRing.{u}) (D : N.Carrier → N.Carrier),
      IsNearRingLeibniz N D →
      D N.one = N.zero ∧
      D N.zero = N.zero ∧
      ((∀ a b, D (N.add a b) = N.add (D a) (D b)) →
        ∀ n : Nat, D (nearNatCast N n) = N.zero)) := by
  sorry

end OMA.S_mo_457109
