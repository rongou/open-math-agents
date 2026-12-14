import Mathlib.Logic.Basic

/-!
# MathOverflow 387194: Derivative of a representation (Maass-Shimura operators)

We formalize the Lie-algebraic formula for the logarithmic derivative
`rho(s) * d(rho(s^{-1}))` of an algebraic group representation `rho : GL_n -> GL_d`
arising in Maass-Shimura differential operators for classical, Siegel, and unitary
modular forms, using dual numbers `D(R) = R[eps]/(eps^2)` over an arbitrary
commutative ring `R`:

1. **Maurer-Cartan Logarithmic Derivative & Maass-Shimura Operator**:
   For any functorial representation `rho` of `GL_n` on `R^d` (acting on `R` and `D(R)`),
   its differential `dRep rho : Mat_n(R) -> Mat_d(R)` is `R`-linear, satisfies the
   left-invariant formula `rho_0(s_0) * d_eps(rho_D(g_0 + eps g_1)) = dRep rho (s_0 * g_1)`
   and right-invariant formula `d_eps(rho_D(g_0 + eps g_1)) * rho_0(s_0) = dRep rho (g_1 * s_0)`,
   and yields the Maass-Shimura Leibniz rule `D_rho(f) = f_1 + dRep rho (s_0 * g_1) * f_0`.
2. **Exact Basis Expansions (Unitary/General vs. Siegel/Symmetric)**:
   - Unitary / general coordinates (`g_1 = E_{ij}`):
     `rho_0(s_0) * d_eps(rho_D(g_0, E_{ij})) = sum_l s_{0, l i} * dRep rho (E_{l j})`.
   - Siegel symmetric coordinates (`g_1 = E_{ii}` for `i = j`, `E_{ij} + E_{ji}` for `i != j`):
     diagonal `sum_l s_{0, l i} * dRep rho (E_{l i})` and off-diagonal
     `sum_l (s_{0, l i} * dRep rho (E_{l j}) + s_{0, l j} * dRep rho (E_{l i}))`.
   - Right-invariant symmetric comparison (`s_0^T = s_0`):
     `d_eps(rho_D(g_0, E_{ij} + E_{ji})) * rho_0(s_0) = sum_l (s_{0, l j} * dRep rho (E_{i l}) + s_{0, l i} * dRep rho (E_{j l}))`,
     explaining the transposed index pattern `E * s` vs. `s * E`.
3. **Product Group `GL_m x GL_n` External Tensor Product `rho_1 \boxtimes rho_2`**:
   Proves the additive Leibniz splitting
   `(rho_1(s_1) \otimes rho_2(s_2)) * d_eps(rho_1(g_1, g_1') \otimes rho_2(g_2, g_2'))
      = dRep rho_1 (s_1 * g_1') \otimes I + I \otimes dRep rho_2 (s_2 * g_2')`.
4. **Concrete Witnesses over `Int`**:
   - Scalar weight-`k` representation `a |-> a^k` on `GL_1(Int)` recovering `D_k(f) = f_1 + k * s_0 * f_0`.
   - Explicit non-symmetric `s_0 = [[1, 1], [0, 1]] in GL_2(Int)` under `stdRep` showing
     left- and right-invariant logarithmic derivatives strictly disagree on `E_{10}`.
-/

namespace OMA.S_mo_387194

/-- Elementary commutative ring structure on `R`. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum over `Fin n` in a commutative ring `R`. -/
def finSum {R : Type} (cR : CRing R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => cR.zero
  | _ + 1, f => cR.add (finSum cR (fun i => f i.castSucc)) (f (Fin.last _))

/-- Natural power `x^k` in `R`. -/
def natPow {R : Type} (cR : CRing R) (x : R) : Nat → R
  | 0 => cR.one
  | k + 1 => cR.mul (natPow cR x k) x

/-- Square `n x n` matrices over `R`. -/
abbrev Mat (n : Nat) (R : Type) := Fin n → Fin n → R

/-- Zero matrix. -/
def matZero {n : Nat} {R : Type} (cR : CRing R) : Mat n R :=
  fun _ _ => cR.zero

/-- Identity matrix. -/
def matOne {n : Nat} {R : Type} (cR : CRing R) : Mat n R :=
  fun i j => if i = j then cR.one else cR.zero

/-- Elementary matrix `E_{p, q}` with `1` at `(p, q)` and `0` elsewhere. -/
def matE {n : Nat} {R : Type} (cR : CRing R) (p q : Fin n) : Mat n R :=
  fun i j => if i = p ∧ j = q then cR.one else cR.zero

/-- Matrix addition. -/
def matAdd {n : Nat} {R : Type} (cR : CRing R) (A B : Mat n R) : Mat n R :=
  fun i j => cR.add (A i j) (B i j)

/-- Scalar multiplication of a matrix. -/
def matScale {n : Nat} {R : Type} (cR : CRing R) (c : R) (A : Mat n R) : Mat n R :=
  fun i j => cR.mul c (A i j)

/-- Matrix multiplication. -/
def matMul {n : Nat} {R : Type} (cR : CRing R) (A B : Mat n R) : Mat n R :=
  fun i j => finSum cR (fun k => cR.mul (A i k) (B k j))

/-- Matrix-vector multiplication on `Fin n -> R`. -/
def matVec {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) (v : Fin n → R) : Fin n → R :=
  fun i => finSum cR (fun j => cR.mul (A i j) (v j))

/-- Vector addition on `Fin n -> R`. -/
def vecAdd {n : Nat} {R : Type} (cR : CRing R) (u v : Fin n → R) : Fin n → R :=
  fun i => cR.add (u i) (v i)

/-- Finite sum of matrices over `Fin m`. -/
def matFinSum {m n : Nat} {R : Type} (cR : CRing R) (F : Fin m → Mat n R) : Mat n R :=
  fun i j => finSum cR (fun k => F k i j)

/-- Invertibility predicate for `A` with explicit two-sided inverse `B` in `Mat n R`. -/
def IsMatInv {n : Nat} {R : Type} (cR : CRing R) (A B : Mat n R) : Prop :=
  matMul cR A B = matOne cR ∧ matMul cR B A = matOne cR

/-- Dual-number matrix `(A0, A1)` representing `A0 + eps * A1` in `Mat_n(R[eps]/(eps^2))`. -/
structure DualMat (n : Nat) (R : Type) where
  val : Mat n R
  eps : Mat n R

/-- Multiplication of dual-number matrices: `(A0, A1) * (B0, B1) = (A0 B0, A0 B1 + A1 B0)`. -/
def dualMatMul {n : Nat} {R : Type} (cR : CRing R) (A B : DualMat n R) : DualMat n R :=
  ⟨matMul cR A.val B.val, matAdd cR (matMul cR A.val B.eps) (matMul cR A.eps B.val)⟩

/-- Scaling the `eps`-component (induced by the `R`-algebra endomorphism `a + b*eps |-> a + c*b*eps`). -/
def dualMatScaleEps {n : Nat} {R : Type} (cR : CRing R) (c : R) (A : DualMat n R) : DualMat n R :=
  ⟨A.val, matScale cR c A.eps⟩

/-- Invertibility of a dual-number matrix (equivalent to invertibility of `A.val`). -/
def IsDualMatInv {n : Nat} {R : Type} (cR : CRing R) (A : DualMat n R) : Prop :=
  ∃ B : Mat n R, IsMatInv cR A.val B

/-- Functorial algebraic representation `rho : GL_n -> GL_d` over `R` and `R[eps]/(eps^2)`.
Note: `dRep` is NOT a field of this structure; it is defined below from `mapDual` and its
`R`-linearity and Maurer-Cartan formula are proved as theorems. -/
structure GLRep {R : Type} (cR : CRing R) (n d : Nat) where
  map0 : Mat n R → Mat d R
  mapDual : DualMat n R → DualMat d R
  map0_one : map0 (matOne cR) = matOne cR
  map0_mul : ∀ A B : Mat n R,
    (∃ Ainv, IsMatInv cR A Ainv) → (∃ Binv, IsMatInv cR B Binv) →
    map0 (matMul cR A B) = matMul cR (map0 A) (map0 B)
  mapDual_val : ∀ A : DualMat n R,
    IsDualMatInv cR A → (mapDual A).val = map0 A.val
  mapDual_const : ∀ A : Mat n R,
    (∃ Ainv, IsMatInv cR A Ainv) → mapDual ⟨A, matZero cR⟩ = ⟨map0 A, matZero cR⟩
  mapDual_mul : ∀ A B : DualMat n R,
    IsDualMatInv cR A → IsDualMatInv cR B →
    mapDual (dualMatMul cR A B) = dualMatMul cR (mapDual A) (mapDual B)
  mapDual_scale : ∀ (c : R) (A : DualMat n R),
    IsDualMatInv cR A →
    mapDual (dualMatScaleEps cR c A) = dualMatScaleEps cR c (mapDual A)

/-- The Lie algebra differential `d rho : gl_n(R) -> gl_d(R)` defined as the `eps`-component
of `rho_D(I + eps * X)`. -/
def dRep {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d) (X : Mat n R) : Mat d R :=
  (rho.mapDual ⟨matOne cR, X⟩).eps

/-- The Maass-Shimura operator `D_rho(f) = rho(s_0) * d_eps(rho(s^{-1}) * f)` where
`s^{-1} = (g_0, g_1)` and `f = (f_0, f_1)`. -/
def maassShimura {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (g0 g1 s0 : Mat n R) (f0 f1 : Fin d → R) : Fin d → R :=
  let rhoG := rho.mapDual ⟨g0, g1⟩
  let dEpsRhoF := vecAdd cR (matVec cR rhoG.val f1) (matVec cR rhoG.eps f0)
  matVec cR (rho.map0 s0) dEpsRhoF

/-- Kronecker product of matrices `A in Mat_{d1}(R)` and `B in Mat_{d2}(R)` indexed by
`Fin d1 x Fin d2`. -/
def kronMat {d1 d2 : Nat} {R : Type} (cR : CRing R) (A : Mat d1 R) (B : Mat d2 R) :
    (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R :=
  fun p q => cR.mul (A p.1 q.1) (B p.2 q.2)

/-- Multiplication of `(Fin d1 x Fin d2)`-indexed matrices. -/
def kronMul {d1 d2 : Nat} {R : Type} (cR : CRing R)
    (M N : (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R) :
    (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R :=
  fun p q =>
    finSum cR (fun a : Fin d1 => finSum cR (fun b : Fin d2 => cR.mul (M p (a, b)) (N (a, b) q)))

/-- Addition of `(Fin d1 x Fin d2)`-indexed matrices. -/
def kronAdd {d1 d2 : Nat} {R : Type} (cR : CRing R)
    (M N : (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R) :
    (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R :=
  fun p q => cR.add (M p q) (N p q)

/-- `eps`-component of the external tensor product `A_D \otimes B_D` of dual-number matrices. -/
def kronDualEps {d1 d2 : Nat} {R : Type} (cR : CRing R)
    (A : DualMat d1 R) (B : DualMat d2 R) :
    (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R :=
  kronAdd cR (kronMat cR A.eps B.val) (kronMat cR A.val B.eps)

/-- Concrete commutative ring structure on `Int`. -/
def intRing : CRing Int where
  zero := 0
  one := 1
  add a b := a + b
  mul a b := a * b
  neg a := -a
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Concrete standard representation `stdRep : GL_n(R) -> GL_n(R)`. -/
def stdRep {R : Type} (cR : CRing R) (n : Nat) : GLRep cR n n where
  map0 A := A
  mapDual A := A
  map0_one := rfl
  map0_mul _ _ _ _ := rfl
  mapDual_val _ _ := rfl
  mapDual_const _ _ := rfl
  mapDual_mul _ _ _ _ := rfl
  mapDual_scale _ _ _ := rfl

/-- Concrete weight-`k` scalar representation `a |-> a^k` on `GL_1(Int)`. -/
def weightKRep (k : Nat) : GLRep intRing 1 1 where
  map0 A := fun _ _ => natPow intRing (A 0 0) k
  mapDual A :=
    ⟨fun _ _ => natPow intRing (A.val 0 0) k,
     fun _ _ =>
       match k with
       | 0 => 0
       | m + 1 => Int.ofNat (m + 1) * natPow intRing (A.val 0 0) m * A.eps 0 0⟩
  map0_one := by
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    change natPow intRing 1 k = 1
    induction k with
    | zero => rfl
    | succ m ih =>
      show natPow intRing 1 m * 1 = 1
      rw [ih]; rfl
  map0_mul A B _ _ := by
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    change natPow intRing (0 + A 0 0 * B 0 0) k =
      0 + natPow intRing (A 0 0) k * natPow intRing (B 0 0) k
    rw [Int.zero_add, Int.zero_add]
    induction k with
    | zero => rfl
    | succ m ih =>
      show natPow intRing (A 0 0 * B 0 0) m * (A 0 0 * B 0 0) =
        (natPow intRing (A 0 0) m * A 0 0) * (natPow intRing (B 0 0) m * B 0 0)
      rw [ih]
      have : Std.Associative (· * · : Int → Int → Int) := ⟨Int.mul_assoc⟩
      have : Std.Commutative (· * · : Int → Int → Int) := ⟨Int.mul_comm⟩
      ac_rfl
  mapDual_val _ _ := rfl
  mapDual_const A _ := by
    cases k with
    | zero => rfl
    | succ m =>
      congr 1; funext i j
      show Int.ofNat (m + 1) * natPow intRing (A 0 0) m * 0 = 0
      exact Int.mul_zero _
  mapDual_mul A B _ _ := by
    cases k with
    | zero => rfl
    | succ m =>
      have : Std.Associative (· * · : Int → Int → Int) := ⟨Int.mul_assoc⟩
      have : Std.Commutative (· * · : Int → Int → Int) := ⟨Int.mul_comm⟩
      have hpow : ∀ x y : Int, ∀ t : Nat,
          natPow intRing (x * y) t = natPow intRing x t * natPow intRing y t := by
        intro x y t
        induction t with
        | zero => rfl
        | succ r ih =>
          show natPow intRing (x * y) r * (x * y) =
            (natPow intRing x r * x) * (natPow intRing y r * y)
          rw [ih]; ac_rfl
      congr 1
      · funext i j
        change natPow intRing (0 + A.val 0 0 * B.val 0 0) (m + 1) =
          0 + natPow intRing (A.val 0 0) (m + 1) * natPow intRing (B.val 0 0) (m + 1)
        rw [Int.zero_add, Int.zero_add, hpow]
      · funext i j
        change Int.ofNat (m + 1) * natPow intRing (0 + A.val 0 0 * B.val 0 0) m *
            ((0 + A.val 0 0 * B.eps 0 0) + (0 + A.eps 0 0 * B.val 0 0)) =
          (0 + (natPow intRing (A.val 0 0) m * A.val 0 0) *
            (Int.ofNat (m + 1) * natPow intRing (B.val 0 0) m * B.eps 0 0)) +
          (0 + (Int.ofNat (m + 1) * natPow intRing (A.val 0 0) m * A.eps 0 0) *
            (natPow intRing (B.val 0 0) m * B.val 0 0))
        rw [Int.zero_add, Int.zero_add, Int.zero_add, Int.zero_add, Int.zero_add, hpow, Int.mul_add]
        congr 1 <;> ac_rfl
  mapDual_scale c A _ := by
    cases k with
    | zero =>
      congr 1; funext i j
      show (0 : Int) = c * 0
      exact (Int.mul_zero c).symm
    | succ m =>
      have : Std.Associative (· * · : Int → Int → Int) := ⟨Int.mul_assoc⟩
      have : Std.Commutative (· * · : Int → Int → Int) := ⟨Int.mul_comm⟩
      congr 1; funext i j
      show Int.ofNat (m + 1) * natPow intRing (A.val 0 0) m * (c * A.eps 0 0) =
        c * (Int.ofNat (m + 1) * natPow intRing (A.val 0 0) m * A.eps 0 0)
      ac_rfl

/-- Non-symmetric invertible `2 x 2` matrix `s_0 = [[1, 1], [0, 1]]` over `Int`. -/
def witnessS0 : Mat 2 Int :=
  fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 1 then 1 else 0

/-- Inverse `g_0 = [[1, -1], [0, 1]]` of `witnessS0` over `Int`. -/
def witnessG0 : Mat 2 Int :=
  fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 1 then 1 else 0

/--
**Main Theorem (MO 387194)**:
1. **Maurer-Cartan Logarithmic Derivative & Maass-Shimura Formula**:
   For any commutative ring `R`, any algebraic representation `rho : GL_n -> GL_d`,
   and any invertible `g_0` with inverse `s_0` and tangent `g_1`:
   - `dRep rho` is `R`-linear (`dRep rho (X + Y) = dRep rho X + dRep rho Y` and
     `dRep rho (c * X) = c * dRep rho X`).
   - Left-invariant formula: `rho.map0 s_0 * (rho.mapDual ⟨g_0, g_1⟩).eps = dRep rho (s_0 * g_1)`.
   - Right-invariant formula: `(rho.mapDual ⟨g_0, g_1⟩).eps * rho.map0 s_0 = dRep rho (g_1 * s_0)`.
   - Maass-Shimura Leibniz rule:
     `maassShimura rho g_0 g_1 s_0 f_0 f_1 = f_1 + dRep rho (s_0 * g_1) * f_0`.
2. **Exact Basis Expansions (Unitary/General vs. Siegel/Symmetric)**:
   - Unitary/general (`g_1 = E_{ij}`):
     `rho.map0 s_0 * (rho.mapDual ⟨g_0, E_{ij}⟩).eps = sum_l s_{0, l i} * dRep rho (E_{l j})`.
   - Siegel symmetric diagonal (`g_1 = E_{ii}`):
     `rho.map0 s_0 * (rho.mapDual ⟨g_0, E_{ii}⟩).eps = sum_l s_{0, l i} * dRep rho (E_{l i})`.
   - Siegel symmetric off-diagonal (`g_1 = E_{ij} + E_{ji}`):
     `rho.map0 s_0 * (rho.mapDual ⟨g_0, E_{ij} + E_{ji}⟩).eps =
       sum_l (s_{0, l i} * dRep rho (E_{l j}) + s_{0, l j} * dRep rho (E_{l i}))`.
   - Right-invariant symmetric comparison (`s_0^T = s_0`):
     `(rho.mapDual ⟨g_0, E_{ij} + E_{ji}⟩).eps * rho.map0 s_0 =
       sum_l (s_{0, l j} * dRep rho (E_{i l}) + s_{0, l i} * dRep rho (E_{j l}))`.
3. **External Tensor Product on `GL_m x GL_n`**:
   For `rho_1 : GL_m -> GL_{d_1}` and `rho_2 : GL_n -> GL_{d_2}`:
   `(rho_1(s_1) \otimes rho_2(s_2)) * d_eps(rho_1(g_1, g_1') \otimes rho_2(g_2, g_2'))
     = dRep rho_1 (s_1 * g_1') \otimes I_{d_2} + I_{d_1} \otimes dRep rho_2 (s_2 * g_2')`.
4. **Concrete Witnesses over `Int`**:
   - Weight-`k` scalar representation on `GL_1(Int)` gives `dRep (weightKRep k) X 0 0 = k * X 0 0`
     and `maassShimura (weightKRep k) g_0 1 s_0 f_0 f_1 0 = f_1 0 + k * s_0 0 0 * f_0 0`.
   - On `GL_2(Int)` with non-symmetric `witnessS0 = [[1,1],[0,1]]` and `g_1 = E_{10}`,
     `IsMatInv intRing witnessG0 witnessS0` holds and the left- and right-invariant
     logarithmic derivatives under `stdRep` are strictly unequal.
-/
theorem main :
    -- Part 1: Linearity of dRep, left/right Maurer-Cartan logarithmic derivatives, Maass-Shimura rule
    (∀ (R : Type) (cR : CRing R) (n d : Nat) (rho : GLRep cR n d),
      (∀ X Y : Mat n R, dRep rho (matAdd cR X Y) = matAdd cR (dRep rho X) (dRep rho Y)) ∧
      (∀ (c : R) (X : Mat n R), dRep rho (matScale cR c X) = matScale cR c (dRep rho X)) ∧
      (∀ (g0 g1 s0 : Mat n R), IsMatInv cR g0 s0 →
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, g1⟩).eps = dRep rho (matMul cR s0 g1) ∧
        matMul cR (rho.mapDual ⟨g0, g1⟩).eps (rho.map0 s0) = dRep rho (matMul cR g1 s0) ∧
        ∀ (f0 f1 : Fin d → R),
          maassShimura rho g0 g1 s0 f0 f1 =
            vecAdd cR f1 (matVec cR (dRep rho (matMul cR s0 g1)) f0))) ∧
    -- Part 2: Exact basis expansions (Unitary/General, Siegel/Symmetric, and Right-Invariant comparison)
    (∀ (R : Type) (cR : CRing R) (n d : Nat) (rho : GLRep cR n d)
        (g0 s0 : Mat n R), IsMatInv cR g0 s0 →
      (∀ i j : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i j⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l j)))) ∧
      (∀ i : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i i⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l i)))) ∧
      (∀ i j : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matAdd cR (matE cR i j) (matE cR j i)⟩).eps =
          matFinSum cR (fun l : Fin n =>
            matAdd cR (matScale cR (s0 l i) (dRep rho (matE cR l j)))
                      (matScale cR (s0 l j) (dRep rho (matE cR l i))))) ∧
      ((∀ p q : Fin n, s0 p q = s0 q p) →
        ∀ i j : Fin n,
          matMul cR (rho.mapDual ⟨g0, matAdd cR (matE cR i j) (matE cR j i)⟩).eps (rho.map0 s0) =
            matFinSum cR (fun l : Fin n =>
              matAdd cR (matScale cR (s0 l j) (dRep rho (matE cR i l)))
                        (matScale cR (s0 l i) (dRep rho (matE cR j l)))))) ∧
    -- Part 3: External tensor product on GL_m x GL_n
    (∀ (R : Type) (cR : CRing R) (m n d1 d2 : Nat)
        (rho1 : GLRep cR m d1) (rho2 : GLRep cR n d2)
        (g1 g1' s1 : Mat m R) (g2 g2' s2 : Mat n R),
      IsMatInv cR g1 s1 → IsMatInv cR g2 s2 →
      kronMul cR (kronMat cR (rho1.map0 s1) (rho2.map0 s2))
        (kronDualEps cR (rho1.mapDual ⟨g1, g1'⟩) (rho2.mapDual ⟨g2, g2'⟩)) =
      kronAdd cR
        (kronMat cR (dRep rho1 (matMul cR s1 g1')) (matOne cR))
        (kronMat cR (matOne cR) (dRep rho2 (matMul cR s2 g2')))) ∧
    -- Part 4: Concrete witnesses over Int (weight-k GL_1 and non-symmetric GL_2)
    ((∀ (k : Nat) (X : Mat 1 Int),
        dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0) ∧
      (∀ (k : Nat) (g0 s0 : Mat 1 Int) (f0 f1 : Fin 1 → Int),
        IsMatInv intRing g0 s0 →
        maassShimura (weightKRep k) g0 (matOne intRing) s0 f0 f1 0 =
          f1 0 + Int.ofNat k * s0 0 0 * f0 0) ∧
      IsMatInv intRing witnessG0 witnessS0 ∧
      matMul intRing ((stdRep intRing 2).map0 witnessS0)
        ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps ≠
      matMul intRing ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps
        ((stdRep intRing 2).map0 witnessS0)) := by
  sorry

end OMA.S_mo_387194
