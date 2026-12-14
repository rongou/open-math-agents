import Mathlib.Logic.Basic

/-!
# MathOverflow 258493: Mod p Reduction of Weyl Groups and Their Polynomial Invariants

Formalizes the rank-2 Cartan–Weyl group `W(m) ⊂ GL₂(ℤ)` attached to the symmetric
Cartan matrix `C_m = [[2, -m], [-m, 2]]`, its mod-`p` reduction `W_p ⊂ GL₂(ℤ/pℤ)`,
and its formal polynomial invariants in the affine (`m = 2`, type `Ã₁`) and
indefinite (`m = 3`) regimes:

1. **General Rank-2 Cartan–Weyl Group `W(m)`**:
   Simple reflections `s₁(m), s₂(m)` are involutions of determinant `-1`, the Coxeter
   element `c(m) = s₁(m) s₂(m)` has determinant `1` and satisfies dihedral inversion
   `s₁ c s₁ = c⁻¹`, and the Cartan–Tits quadratic form `Q_m(x, y) = x² - mxy + y²`
   is `W(m)`-invariant over `ℤ` for all `m : ℤ`.
2. **Affine Type `Ã₁` (`m = 2`) — Structure of `W` and `W_p`**:
   Over `ℤ`, `c(2)^k = [[1 + 2k, -2k], [2k, 1 - 2k]]` so `W(2) ≅ D_∞` is infinite.
   Mod `2`, `W_2` collapses to the trivial group. For every odd `p ≥ 3`,
   `c(2)^k ≡ I (mod p) ↔ p ∣ k`, so `c(2) mod p` has exact order `p` (`W_p ≅ D_p`).
3. **Affine Type `Ã₁` (`m = 2`) — Genuine Mod-`p` Polynomial Invariant**:
   For every odd prime `p`, the formal degree-`p` polynomial
   `P_p(X, Y) = X^p - X (X - Y)^{p-1}` (dehomogenized at `Y = 1` in `ℤ[T]`) is
   formally `W_p`-invariant mod `p` under both `s₁(2)` and `s₂(2)`, is non-zero in
   `(ℤ/pℤ)[T]`, and is NOT `W(2)`-invariant over `ℤ`.
4. **Indefinite Type (`m = 3`) — Infiniteness over `ℤ` and Mod-`p` Group Regimes**:
   Over `ℤ`, `W(3)` is infinite (`c(3)^k ≠ I` for all `k ≥ 1`). Mod `p`, `W_p` realizes
   all four arithmetic regimes: `p = 3` (`p ∣ m`, abelian `C₂ × C₂`, `ord(c) = 2`),
   `p = 5` (ramified `5 ∣ 3² - 4`, `ord(c) = 5`), `p = 7` (inert, `ord(c) = 4 ∣ 7 + 1`),
   and `p = 11` (split, `ord(c) = 5 ∣ 11 - 1`).
5. **Indefinite Type (`m = 3`) — Mod-`p` Polynomial Invariant Splitting & Collapse**:
   At `p = 3`, `x²` and `y²` become individually formally `W₃`-invariant mod `3`
   (while `x²` is not `W(3)`-invariant over `ℤ`). At `p = 5`, the Cartan–Tits form
   collapses to `(x + y)² (mod 5)` and `x + y` becomes a mod-`5` semi-invariant.
-/

namespace OMA.S_mo_258493

/-- `2 × 2` integer matrix `(a, b, c, d)` representing `[[a, b], [c, d]]`. -/
abbrev Mat2 := Int × Int × Int × Int

def mId : Mat2 := (1, 0, 0, 1)

def mMul (A B : Mat2) : Mat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

def mDet (A : Mat2) : Int := A.1 * A.2.2.2 - A.2.1 * A.2.2.1

def mPow (A : Mat2) : Nat → Mat2
  | 0 => mId
  | n + 1 => mMul (mPow A n) A

def matModEq (p : Int) (A B : Mat2) : Prop :=
  p ∣ (A.1 - B.1) ∧ p ∣ (A.2.1 - B.2.1) ∧ p ∣ (A.2.2.1 - B.2.2.1) ∧ p ∣ (A.2.2.2 - B.2.2.2)

def actVec (A : Mat2) (v : Int × Int) : Int × Int :=
  (A.1 * v.1 + A.2.1 * v.2, A.2.2.1 * v.1 + A.2.2.2 * v.2)

/-- First simple reflection for the rank-2 Cartan matrix `[[2, -m], [-m, 2]]`. -/
def s1 (m : Int) : Mat2 := (-1, m, 0, 1)

/-- Second simple reflection for the rank-2 Cartan matrix `[[2, -m], [-m, 2]]`. -/
def s2 (m : Int) : Mat2 := (1, 0, m, -1)

/-- Coxeter element `s₁(m) s₂(m)`. -/
def cox (m : Int) : Mat2 := mMul (s1 m) (s2 m)

/-- Cartan–Tits quadratic form `Q_m(x, y) = x² - m x y + y²`. -/
def cartanForm (m : Int) (v : Int × Int) : Int :=
  v.1 * v.1 - m * v.1 * v.2 + v.2 * v.2

/-- Primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Finite sum `∑_{i < n} f i` in `Int`. -/
def natSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- Formal univariate polynomial `∑_k f k · T^k ∈ ℤ[T]`. -/
abbrev Poly := Nat → Int

def pZero : Poly := fun _ => 0
def pConst (c : Int) : Poly := fun k => if k = 0 then c else 0
def pVar : Poly := fun k => if k = 1 then 1 else 0
def pAdd (f g : Poly) : Poly := fun k => f k + g k
def pSub (f g : Poly) : Poly := fun k => f k - g k
def pMul (f g : Poly) : Poly := fun n => natSum (n + 1) (fun i => f i * g (n - i))

def pPow (f : Poly) : Nat → Poly
  | 0 => pConst 1
  | n + 1 => pMul (pPow f n) f

/-- Coefficient-wise congruence of formal polynomials modulo `p`. -/
def pModEq (p : Int) (f g : Poly) : Prop :=
  ∀ k : Nat, p ∣ (f k - g k)

/-- Affine degree-`p` invariant polynomial `X^p - X · (X - Y)^{p-1}` evaluated on `(X, Y)`. -/
def affineInv (p : Nat) (X Y : Poly) : Poly :=
  pSub (pPow X p) (pMul X (pPow (pSub X Y) (p - 1)))

theorem main :
    -- 1. General rank-2 Cartan–Weyl group W(m) and Cartan–Tits quadratic invariant
    (∀ m : Int,
      mMul (s1 m) (s1 m) = mId ∧
      mMul (s2 m) (s2 m) = mId ∧
      mDet (s1 m) = -1 ∧ mDet (s2 m) = -1 ∧ mDet (cox m) = 1 ∧
      mMul (mMul (s1 m) (cox m)) (s1 m) = mMul (s2 m) (s1 m) ∧
      mMul (cox m) (mMul (s2 m) (s1 m)) = mId ∧
      (∀ v : Int × Int, cartanForm m (actVec (s1 m) v) = cartanForm m v) ∧
      (∀ v : Int × Int, cartanForm m (actVec (s2 m) v) = cartanForm m v)) ∧
    -- 2. Affine type Ã₁ (m = 2): exact powers, infiniteness over ℤ, mod-2 collapse, mod-p D_p
    ((∀ k : Nat, mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int))) ∧
     (∀ k : Nat, 1 ≤ k → mPow (cox 2) k ≠ mId) ∧
     (matModEq 2 (s1 2) mId ∧ matModEq 2 (s2 2) mId) ∧
     (∀ p : Nat, 3 ≤ p → p % 2 = 1 →
       ∀ k : Nat, matModEq (p : Int) (mPow (cox 2) k) mId ↔ p ∣ k)) ∧
    -- 3. Affine type Ã₁ (m = 2): genuine mod-p formal polynomial invariant for every odd prime p
    (∀ p : Nat, IsPrimeNat p → p % 2 = 1 →
      pModEq (p : Int) (affineInv p (pSub (pConst 2) pVar) (pConst 1))
        (affineInv p pVar (pConst 1)) ∧
      affineInv p pVar (pSub (pAdd pVar pVar) (pConst 1)) =
        affineInv p pVar (pConst 1) ∧
      ¬ pModEq (p : Int) (affineInv p pVar (pConst 1)) pZero ∧
      affineInv p (pSub (pConst 2) pVar) (pConst 1) ≠ affineInv p pVar (pConst 1)) ∧
    -- 4. Indefinite type (m = 3): infiniteness over ℤ and four mod-p arithmetic regimes
    ((∀ k : Nat, 1 ≤ k → mPow (cox 3) k ≠ mId) ∧
     (matModEq 3 (mMul (s1 3) (s2 3)) (mMul (s2 3) (s1 3)) ∧
      matModEq 3 (mPow (cox 3) 2) mId ∧ ¬ matModEq 3 (cox 3) mId) ∧
     (matModEq 5 (mPow (cox 3) 5) mId ∧
      ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 5 (mPow (cox 3) k) mId) ∧
     (matModEq 7 (mPow (cox 3) 4) mId ∧
      ∀ k : Nat, 1 ≤ k → k < 4 → ¬ matModEq 7 (mPow (cox 3) k) mId) ∧
     (matModEq 11 (mPow (cox 3) 5) mId ∧
      ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 11 (mPow (cox 3) k) mId)) ∧
    -- 5. Indefinite type (m = 3): mod-3 invariant splitting and mod-5 form collapse
    ((pModEq 3 (pPow (pSub (pConst 3) pVar) 2) (pPow pVar 2) ∧
      pModEq 3 (pPow (pSub (pMul (pConst 3) pVar) (pConst 1)) 2) (pPow (pConst 1) 2) ∧
      pPow (pSub (pConst 3) pVar) 2 ≠ pPow pVar 2) ∧
     ((∀ v : Int × Int, (5 : Int) ∣ (cartanForm 3 v - (v.1 + v.2) * (v.1 + v.2))) ∧
      (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s1 3) v).1 + (actVec (s1 3) v).2 + (v.1 + v.2))) ∧
      (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s2 3) v).1 + (actVec (s2 3) v).2 + (v.1 + v.2))))) := by
  sorry

end OMA.S_mo_258493
