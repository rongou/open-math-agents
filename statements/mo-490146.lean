import Mathlib.Data.Rat.Defs

/-!
# First Non-Zero Eigenvalue of the Laplacian on SO(n) (MathOverflow 490146)

Formalization of the first non-zero eigenvalue of the Laplace-Beltrami operator
on the special orthogonal group `SO(n)` (`n >= 3`) with its standard bi-invariant
Riemannian metrics:
1. Explicit computation of the Killing form `B_{so(n)}(X, Y) = (n - 2) * Tr(X Y)`
   on the Lie algebra `so(n)` of skew-symmetric `n x n` matrices, and the exact
   metric conversion `-B_{so(n)}(X, Y) = 2(n - 2) * (-1/2 * Tr(X Y))`, together
   with orthonormality of the basis `{E_{ab} : a < b}` for the trace metric.
2. Explicit computation of the negative Casimir operator on the standard
   representation `Q^n`:
   `-Omega_tr = (n - 1) * I_n` and `-Omega_{g_0} = ((n - 1) / (2 * (n - 2))) * I_n`.
3. Freudenthal Casimir eigenvalue minimum theorem over all non-zero dominant
   integral weights of `SO(n)` (both odd `B_r` and even `D_r`, all `n >= 3`):
   - `casimirTr n lam >= n - 1` and `casimirKilling n lam >= (n - 1) / (2 * (n - 2))`,
   - with equality if and only if `lam = omega_1 = (1, 0, ..., 0)` (the standard
     representation),
   - plus the explicit `SO(3)` spectrum `k(k + 1)` (trace metric) and
     `k(k + 1) / 2` (minus-Killing metric).
4. Comparison with the half-integer spin representation `omega_spin = (1/2, ..., 1/2)`
   of `Spin(n)`: `casimirTrRat n omega_spin = n(n - 1) / 8` and
   `casimirKillingRat n omega_spin = n(n - 1) / (16 * (n - 2))`, which is strictly
   smaller than `omega_1` iff `3 <= n <= 7`, equal at `n = 8` (triality), and
   strictly larger iff `n >= 9`.
-/

namespace OMA.S_mo_490146

/-- `n x n` rational matrices. -/
abbrev Mat (n : Nat) : Type := Fin n → Fin n → ℚ

/-- Finite sum over `Fin n` in `ℚ`. -/
def sumFin : {n : Nat} → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-- Finite sum over `Fin n` in `Int`. -/
def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

/-- Skew-symmetry predicate defining the Lie algebra `so(n)`. -/
def IsSkew {n : Nat} (A : Mat n) : Prop :=
  ∀ i j : Fin n, A i j = -A j i

/-- Matrix subtraction. -/
def matSub {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j - B i j

/-- Scalar multiplication on `n x n` matrices. -/
def matSmul {n : Nat} (c : ℚ) (A : Mat n) : Mat n :=
  fun i j => c * A i j

/-- Matrix multiplication. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => sumFin (fun k => A i k * B k j)

/-- `n x n` identity matrix. -/
def matId (n : Nat) : Mat n :=
  fun i j => if i = j then 1 else 0

/-- Matrix commutator `[A, B] = A B - B A`. -/
def matBracket {n : Nat} (A B : Mat n) : Mat n :=
  matSub (matMul A B) (matMul B A)

/-- Matrix trace `Tr(A) = sum_i A_{ii}`. -/
def matTrace {n : Nat} (A : Mat n) : ℚ :=
  sumFin (fun i => A i i)

/-- Standard skew-symmetric basis matrix `E_{ab} = e_{ab} - e_{ba}`. -/
def skewBasis {n : Nat} (a b : Fin n) : Mat n :=
  fun i j => (if i = a ∧ j = b then (1 : ℚ) else 0) - (if i = b ∧ j = a then (1 : ℚ) else 0)

/-- The Killing form `B_{so(n)}(X, Y) = Tr_{so(n)}(ad X o ad Y)` evaluated in the
basis `{E_{ab} : a < b}` of `so(n)`. -/
def killingForm {n : Nat} (X Y : Mat n) : ℚ :=
  sumFin (fun a => sumFin (fun b =>
    if a.val < b.val then matBracket X (matBracket Y (skewBasis a b)) a b else 0))

/-- Standard trace bi-invariant inner product `g_tr(X, Y) = -1/2 * Tr(X Y)` on `so(n)`. -/
def traceMetric {n : Nat} (X Y : Mat n) : ℚ :=
  -(matTrace (matMul X Y)) / 2

/-- Minus-Killing bi-invariant inner product `g_0(X, Y) = -B_{so(n)}(X, Y)` on `so(n)`. -/
def killingMetric {n : Nat} (X Y : Mat n) : ℚ :=
  -killingForm X Y

/-- Negative Casimir operator `-Omega_tr = -sum_{a < b} E_{ab}^2` on the standard
representation `Q^n` in the trace-metric normalization. -/
def casimirOpTr (n : Nat) : Mat n :=
  fun i j => -sumFin (fun a => sumFin (fun b =>
    if a.val < b.val then matMul (skewBasis a b) (skewBasis a b) i j else 0))

/-- Negative Casimir operator `-Omega_{g_0} = (1 / (2(n - 2))) * (-Omega_tr)` on the
standard representation `Q^n` in the minus-Killing metric normalization. -/
def casimirOpKilling (n : Nat) : Mat n :=
  matSmul (1 / (2 * ((n : ℚ) - 2))) (casimirOpTr n)

/-- Dominant integral weight condition for `SO(n)` with rank `r = n / 2`:
- for odd `n = 2r + 1` (`B_r`): `lam_0 >= lam_1 >= ... >= lam_{r-1} >= 0`;
- for even `n = 2r` (`D_r`): `lam_0 >= lam_1 >= ... >= lam_{r-2} >= |lam_{r-1}|`. -/
def IsDominantSO (n : Nat) (lam : Fin (n / 2) → Int) : Prop :=
  (∀ i j : Fin (n / 2), i.val < j.val →
    if j.val + 1 = n / 2 ∧ n % 2 = 0 then
      -lam i ≤ lam j ∧ lam j ≤ lam i
    else
      lam j ≤ lam i) ∧
  (n % 2 = 1 → ∀ i : Fin (n / 2), 0 ≤ lam i)

/-- Highest weight `omega_1 = (1, 0, ..., 0)` of the standard representation of `SO(n)`. -/
def stdWeight (n : Nat) : Fin (n / 2) → Int :=
  fun i => if i.val = 0 then 1 else 0

/-- Freudenthal Casimir eigenvalue `<lam, lam + 2*rho>_{g_tr}` in the trace-metric
normalization, where `2*rho_i = n - 2(i + 1)` for `0 <= i < n / 2`. -/
def casimirTr (n : Nat) (lam : Fin (n / 2) → Int) : Int :=
  sumFinInt (fun i => lam i * (lam i + (n : Int) - 2 * ((i.val : Int) + 1)))

/-- Freudenthal Casimir eigenvalue `<lam, lam + 2*rho>_{g_0}` in the minus-Killing
metric normalization `g_0 = -B_{so(n)} = 2(n - 2) * g_tr`. -/
def casimirKilling (n : Nat) (lam : Fin (n / 2) → Int) : ℚ :=
  (casimirTr n lam : ℚ) / (2 * ((n : ℚ) - 2))

/-- Rational Freudenthal Casimir eigenvalue `<lam, lam + 2*rho>_{g_tr}` allowing
half-integer weights of `Spin(n)`. -/
def casimirTrRat (n : Nat) (lam : Fin (n / 2) → ℚ) : ℚ :=
  sumFin (fun i => lam i * (lam i + (n : ℚ) - 2 * ((i.val : ℚ) + 1)))

/-- Rational Freudenthal Casimir eigenvalue `<lam, lam + 2*rho>_{g_0}` in the
minus-Killing metric normalization for `Spin(n)`. -/
def casimirKillingRat (n : Nat) (lam : Fin (n / 2) → ℚ) : ℚ :=
  casimirTrRat n lam / (2 * ((n : ℚ) - 2))

/-- Highest weight `omega_spin = (1/2, ..., 1/2)` of the spin representation of `Spin(n)`. -/
def spinWeight (n : Nat) : Fin (n / 2) → ℚ :=
  fun _ => 1 / 2

/-- Main theorem: First non-zero eigenvalue of the Laplacian on `SO(n)` (`n >= 3`)
under both the trace bi-invariant metric `g_tr` and the minus-Killing metric `g_0`,
together with explicit Killing-form and Casimir-operator identities and the `Spin(n)`
spin-representation comparison (including triality at `n = 8`). -/
theorem main :
    -- 1. Killing form on `so(n)`, metric conversion, and basis orthonormality
    (∀ (n : Nat) (X Y : Mat n), IsSkew X → IsSkew Y →
      killingForm X Y = ((n : ℚ) - 2) * matTrace (matMul X Y) ∧
      killingMetric X Y = 2 * ((n : ℚ) - 2) * traceMetric X Y) ∧
    (∀ (n : Nat) (a b c d : Fin n), a.val < b.val → c.val < d.val →
      IsSkew (skewBasis a b) ∧
      traceMetric (skewBasis a b) (skewBasis c d) =
        if a = c ∧ b = d then 1 else 0) ∧
    -- 2. Explicit negative Casimir operator on the standard representation `Q^n`
    (∀ (n : Nat), 3 ≤ n →
      casimirOpTr n = matSmul ((n : ℚ) - 1) (matId n) ∧
      casimirOpKilling n = matSmul (((n : ℚ) - 1) / (2 * ((n : ℚ) - 2))) (matId n)) ∧
    -- 3. Freudenthal Casimir minimum theorem for `SO(n)` (`n >= 3`)
    (∀ (n : Nat), 3 ≤ n →
      IsDominantSO n (stdWeight n) ∧
      stdWeight n ≠ (fun _ => 0) ∧
      casimirTr n (fun _ => 0) = 0 ∧
      casimirTr n (stdWeight n) = (n : Int) - 1 ∧
      casimirKilling n (stdWeight n) = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ∧
      (∀ lam : Fin (n / 2) → Int, IsDominantSO n lam → lam ≠ (fun _ => 0) →
        ((n : Int) - 1 ≤ casimirTr n lam ∧
         ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ≤ casimirKilling n lam) ∧
        (casimirTr n lam = (n : Int) - 1 ↔ lam = stdWeight n) ∧
        (casimirKilling n lam = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ lam = stdWeight n))) ∧
    -- 4. Explicit `SO(3)` spectrum
    (∀ k : Nat,
      IsDominantSO 3 (fun _ => (k : Int)) ∧
      casimirTr 3 (fun _ => (k : Int)) = (k : Int) * ((k : Int) + 1) ∧
      casimirKilling 3 (fun _ => (k : Int)) = ((k : ℚ) * ((k : ℚ) + 1)) / 2) ∧
    -- 5. `Spin(n)` spin-representation comparison and `n = 8` triality
    (∀ (n : Nat), 3 ≤ n →
      casimirTrRat n (spinWeight n) = ((n : ℚ) * ((n : ℚ) - 1)) / 8 ∧
      casimirKillingRat n (spinWeight n) =
        ((n : ℚ) * ((n : ℚ) - 1)) / (16 * ((n : ℚ) - 2)) ∧
      (casimirTrRat n (spinWeight n) < (n : ℚ) - 1 ↔ n < 8) ∧
      (casimirTrRat n (spinWeight n) = (n : ℚ) - 1 ↔ n = 8) ∧
      (casimirTrRat n (spinWeight n) > (n : ℚ) - 1 ↔ 8 < n) ∧
      (casimirKillingRat n (spinWeight n) < ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ n < 8) ∧
      (casimirKillingRat n (spinWeight n) = ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ n = 8) ∧
      (casimirKillingRat n (spinWeight n) > ((n : ℚ) - 1) / (2 * ((n : ℚ) - 2)) ↔ 8 < n)) := by
  sorry

end OMA.S_mo_490146
