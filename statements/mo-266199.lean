import Mathlib.Logic.Basic

/-!
# Reconciling Polishchuk and Zwegers on the Appell-Lerch sum (MO 266199)

Formalization of the complete algebraic reconciliation between Polishchuk's rank-2
vector bundle viewpoint (`kappa_a(z; q)` packaged with `theta`) and Zwegers's
non-holomorphic completion (`mu_tilde = mu + R`):

1. **Exact term-by-term and partial-sum algebraic identity**:
   Over any field `K` (witnessed concretely by `F_3`, and applicable to `C`), setting
   `q = r^2`, `alpha = w^2`, `beta = alpha^{-1}`, `z = -r * zeta`, Zwegers's Lerch
   summand `(-1)^n r^{n(n+1)} zeta^n / (1 - alpha q^n)` and Polishchuk's Appell
   summand `r^{n^2} (-r zeta)^n / (q^n - alpha^{-1})` satisfy the literal identity
   `(w / theta) * T_Zweg(n) = -(w^{-1} / theta) * T_Pol(n)` for every `n : Int`,
   and hence identically for every symmetric partial sum `sum_{n = -N}^{N}`.

2. **Upper-triangular rank-2 bundle cocycles and Zwegers's scalar anomaly**:
   Packaging `(kappa, theta)` as a section of a rank-2 extension with upper-triangular
   automorphy factor `M(g) = [[a(g), c(g)], [0, d(g)]]` (`d(g) != 0`), the matrix
   1-cocycle law `M(g1 * g2) = M(g1) * M(g2)` is equivalent to `a, d` being characters
   and `c(g1 * g2) = a(g1) c(g2) + c(g1) d(g2)`, which induces the ratio character
   `chi(g) = a(g)/d(g)` and the twisted 1-cocycle `b(g) = c(g)/d(g)` satisfying
   `b(g1 * g2) = chi(g1) b(g2) + b(g1)`. The scalar ratio `mu = kappa / theta`
   automatically transforms by Zwegers's inhomogeneous law
   `mu(g . x) = chi(g) * mu(x) + b(g)`.

3. **Exact three-way reconciliation theorem (Completion <-> Coboundary <-> Splitting)**:
   For any scalar correction `R : X -> K` and completion `muTilde = mu + R`, the
   following three conditions are strictly equivalent:
   - (i) `muTilde` transforms purely multiplicatively (`muTilde(g . x) = chi(g) muTilde(x)`);
   - (ii) `R` trivializes the shadow cocycle `b` (`R(g . x) - chi(g) R(x) = -b(g)`);
   - (iii) the unipotent gauge transformation `U(R) = [[1, R], [0, 1]]` diagonalizes
     the rank-2 automorphy factor: `U(R(g . x)) * M(g) * U(-R(x)) = diag(a(g), d(g))`.

4. **Non-splitting obstruction and non-holomorphic (universal-cover) trivialization**:
   For a non-trivial unipotent extension `M = [[1, b0], [0, 1]]` (`b0 != 0`) over the
   translation action `n |-> n + 1` on `Int`, no invariant function `R` (`R(n+1) = R(n)`)
   can split `M`, whereas the non-invariant function `R(n) = -n * b0` explicitly
   trivializes the cocycle and diagonalizes `M` to the identity matrix.
-/

namespace OMA.S_mo_266199

/-- Concrete commutative field `K`. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one
  one_ne_zero : one ≠ zero

/-- Subtraction in a field `K`. -/
def FieldData.sub {K : Type} (F : FieldData K) (x y : K) : K := F.add x (F.neg y)

/-- Natural-number power `x^n` in `K`. -/
def npow {K : Type} (F : FieldData K) (x : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul x (npow F x n)

/-- Integer power `x^n` in `K` (for `x != 0`). -/
def zpow {K : Type} (F : FieldData K) (x : K) : Int → K
  | Int.ofNat n => npow F x n
  | Int.negSucc n => npow F (F.inv x) (n + 1)

/-- Natural-number scalar multiple `n * x` in `K`. -/
def nsmul {K : Type} (F : FieldData K) (x : K) : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (nsmul F x n) x

/-- Integer scalar multiple `n * x` in `K`. -/
def zsmul {K : Type} (F : FieldData K) (x : K) : Int → K
  | Int.ofNat n => nsmul F x n
  | Int.negSucc n => F.neg (nsmul F x (n + 1))

/-- Zwegers's `n`-th Appell-Lerch summand `(-1)^n r^{n(n+1)} zeta^n / (1 - alpha * (r^2)^n)`. -/
def zwegTerm {K : Type} (F : FieldData K) (r alpha zeta : K) (n : Int) : K :=
  F.mul
    (F.mul (zpow F (F.neg F.one) n)
           (F.mul (zpow F r (n * (n + 1))) (zpow F zeta n)))
    (F.inv (F.sub F.one (F.mul alpha (zpow F (F.mul r r) n))))

/-- Polishchuk's `n`-th Appell summand `r^{n^2} z^n / ((r^2)^n - beta)`. -/
def polTerm {K : Type} (F : FieldData K) (r beta z : K) (n : Int) : K :=
  F.mul
    (F.mul (zpow F r (n * n)) (zpow F z n))
    (F.inv (F.sub (zpow F (F.mul r r) n) beta))

/-- Symmetric finite partial sum `sum_{n = -N}^{N} f(n)` in `K`. -/
def symSum {K : Type} (F : FieldData K) (f : Int → K) : Nat → K
  | 0 => f 0
  | N + 1 => F.add (F.add (f (Int.negSucc N)) (symSum F f N)) (f (Int.ofNat (N + 1)))

/-- Upper-triangular `2 x 2` matrix `[[a, c], [0, d]]` over `K`. -/
structure UTMat (K : Type) where
  a : K
  c : K
  d : K

/-- Matrix product of upper-triangular `2 x 2` matrices. -/
def utMul {K : Type} (F : FieldData K) (M N : UTMat K) : UTMat K :=
  ⟨F.mul M.a N.a, F.add (F.mul M.a N.c) (F.mul M.c N.d), F.mul M.d N.d⟩

/-- Unipotent gauge matrix `U(r) = [[1, r], [0, 1]]`. -/
def utUnip {K : Type} (F : FieldData K) (r : K) : UTMat K :=
  ⟨F.one, r, F.one⟩

/-- Diagonal `2 x 2` matrix `[[a, 0], [0, d]]`. -/
def utDiag {K : Type} (F : FieldData K) (a d : K) : UTMat K :=
  ⟨a, F.zero, d⟩

/-- Action of an upper-triangular `2 x 2` matrix on a rank-2 section `(kappa, theta)`. -/
def utAct {K : Type} (F : FieldData K) (M : UTMat K) (v : K × K) : K × K :=
  (F.add (F.mul M.a v.1) (F.mul M.c v.2), F.mul M.d v.2)

/-- Ratio character `chi(M) = a / d` of an upper-triangular automorphy factor `M`. -/
def ratioChar {K : Type} (F : FieldData K) (M : UTMat K) : K :=
  F.mul M.a (F.inv M.d)

/-- Scalar anomaly (shadow cocycle) `b(M) = c / d` of an upper-triangular automorphy factor `M`. -/
def shadowVal {K : Type} (F : FieldData K) (M : UTMat K) : K :=
  F.mul M.c (F.inv M.d)

/-- Main theorem reconciling Polishchuk's rank-2 bundle and Zwegers's completion (MO 266199). -/
theorem main :
    -- (0) Non-vacuity: there exists a concrete field `K` (`F_3`)
    (∃ K : Type, Nonempty (FieldData K)) ∧
    -- (1) Exact term-by-term and symmetric partial-sum identity between Zwegers and Polishchuk
    (∀ {K : Type} (F : FieldData K) (r w zeta theta : K),
      r ≠ F.zero → w ≠ F.zero → zeta ≠ F.zero → theta ≠ F.zero →
      let q := F.mul r r
      let alpha := F.mul w w
      let beta := F.inv alpha
      let z := F.neg (F.mul r zeta)
      (∀ n : Int,
        F.sub F.one (F.mul alpha (zpow F q n)) ≠ F.zero →
        F.mul (F.mul w (F.inv theta)) (zwegTerm F r alpha zeta n) =
        F.mul (F.neg (F.mul (F.inv w) (F.inv theta))) (polTerm F r beta z n)) ∧
      (∀ N : Nat,
        (∀ n : Int, F.sub F.one (F.mul alpha (zpow F q n)) ≠ F.zero) →
        F.mul (F.mul w (F.inv theta)) (symSum F (zwegTerm F r alpha zeta) N) =
        F.mul (F.neg (F.mul (F.inv w) (F.inv theta))) (symSum F (polTerm F r beta z) N))) ∧
    -- (2) Upper-triangular 1-cocycle law induces ratio character and twisted 1-cocycle `b`
    (∀ {K G : Type} (F : FieldData K) (op : G → G → G) (M : G → UTMat K),
      (∀ g, (M g).d ≠ F.zero) →
      (∀ g1 g2, M (op g1 g2) = utMul F (M g1) (M g2)) →
      ∀ g1 g2,
        ratioChar F (M (op g1 g2)) = F.mul (ratioChar F (M g1)) (ratioChar F (M g2)) ∧
        shadowVal F (M (op g1 g2)) =
          F.add (F.mul (ratioChar F (M g1)) (shadowVal F (M g2))) (shadowVal F (M g1))) ∧
    -- (3) Rank-2 section `(kappa, theta)` yields Zwegers's inhomogeneous ratio law
    (∀ {K : Type} (F : FieldData K) (M : UTMat K) (kappa theta kappa' theta' : K),
      M.d ≠ F.zero → theta ≠ F.zero →
      utAct F M (kappa, theta) = (kappa', theta') →
      theta' ≠ F.zero ∧
      F.mul kappa' (F.inv theta') =
        F.add (F.mul (ratioChar F M) (F.mul kappa (F.inv theta))) (shadowVal F M)) ∧
    -- (4) Exact 3-way reconciliation: Zwegers completion <-> coboundary <-> unipotent splitting
    (∀ {K : Type} (F : FieldData K) (M : UTMat K) (mu mu' R R' : K),
      M.d ≠ F.zero →
      mu' = F.add (F.mul (ratioChar F M) mu) (shadowVal F M) →
      ((F.add mu' R' = F.mul (ratioChar F M) (F.add mu R)) ↔
       (F.sub R' (F.mul (ratioChar F M) R) = F.neg (shadowVal F M))) ∧
      ((F.sub R' (F.mul (ratioChar F M) R) = F.neg (shadowVal F M)) ↔
       (utMul F (utMul F (utUnip F R') M) (utUnip F (F.neg R)) = utDiag F M.a M.d))) ∧
    -- (5) Non-splitting obstruction for invariant `R` vs explicit universal-cover trivialization
    (∀ {K : Type} (F : FieldData K) (b0 : K),
      b0 ≠ F.zero →
      let M : UTMat K := ⟨F.one, b0, F.one⟩
      (¬ ∃ R : Int → K,
        (∀ n : Int, R (n + 1) = R n) ∧
        (∀ n : Int, utMul F (utMul F (utUnip F (R (n + 1))) M) (utUnip F (F.neg (R n)))
          = utDiag F F.one F.one)) ∧
      (∀ n : Int,
        let R := fun k : Int => F.neg (zsmul F b0 k)
        utMul F (utMul F (utUnip F (R (n + 1))) M) (utUnip F (F.neg (R n)))
          = utDiag F F.one F.one)) := by
  sorry

end OMA.S_mo_266199
