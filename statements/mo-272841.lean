import Mathlib.Tactic.Ring

namespace OMA.S_mo_272841

/-- Associative unital algebra structure on `Fin d → k` over a field `k`. -/
def isAssocUnitalAlg {k : Type} [Field k] {d : ℕ}
    (mul : (Fin d → k) → (Fin d → k) → (Fin d → k)) (one : Fin d → k) : Prop :=
  (∀ x y : Fin d → k, ∀ a : k, mul (fun i => a * x i) y = fun i => a * mul x y i) ∧
  (∀ x y : Fin d → k, ∀ a : k, mul x (fun i => a * y i) = fun i => a * mul x y i) ∧
  (∀ x y z : Fin d → k, mul (fun i => x i + y i) z = fun i => mul x z i + mul y z i) ∧
  (∀ x y z : Fin d → k, mul x (fun i => y i + z i) = fun i => mul x y i + mul x z i) ∧
  (∀ x y z : Fin d → k, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x : Fin d → k, mul one x = x ∧ mul x one = x)

/-- A `k`-linear form `lam : (Fin d → k) → k`. -/
def isLinearForm {k : Type} [Field k] {d : ℕ} (lam : (Fin d → k) → k) : Prop :=
  (∀ x : Fin d → k, ∀ a : k, lam (fun i => a * x i) = a * lam x) ∧
  (∀ x y : Fin d → k, lam (fun i => x i + y i) = lam x + lam y)

/-- A finite-dimensional symmetric algebra: associative, unital, with a symmetric nondegenerate linear form `lam`. -/
def isSymmetricAlg {k : Type} [Field k] {d : ℕ}
    (mul : (Fin d → k) → (Fin d → k) → (Fin d → k)) (one : Fin d → k)
    (lam : (Fin d → k) → k) : Prop :=
  isAssocUnitalAlg mul one ∧
  isLinearForm lam ∧
  (∀ x y : Fin d → k, lam (mul x y) = lam (mul y x)) ∧
  (∀ x : Fin d → k, (∃ i : Fin d, x i ≠ 0) → ∃ y : Fin d → k, lam (mul x y) ≠ 0)

/-- Sum of `f 0 + ... + f (m - 1)` for `f : ℕ → k`. -/
def sumNat {k : Type} [Field k] (m : ℕ) (f : ℕ → k) : k :=
  match m with
  | 0 => 0
  | m' + 1 => sumNat m' f + f m'

/-- Standard basis vector on `Fin d → k`. -/
def stdBasis {k : Type} [Field k] (d : ℕ) (j : Fin d) : Fin d → k :=
  fun i => if i = j then 1 else 0

/-- Trivial extension multiplication on `(Fin n → k) × (Fin n → k)`, encoded on `Fin (n + n) → k`,
    representing `B ⋉ D(B)` via `(b1, f1) * (b2, f2) = (b1 * b2, b1 · f2 + f1 · b2)`. -/
def trivExtMul {k : Type} [Field k] {n : ℕ}
    (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k))
    (basis : Fin n → (Fin n → k))
    (x y : Fin (n + n) → k) : Fin (n + n) → k :=
  fun idx =>
    let b1 : Fin n → k := fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
    let b2 : Fin n → k := fun i => y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
    let f1 : Fin n → k := fun i => x ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
    let f2 : Fin n → k := fun i => y ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩
    if h : idx.1 < n then
      mulB b1 b2 ⟨idx.1, h⟩
    else
      let j : Fin n := ⟨idx.1 - n, by omega⟩
      let ej := basis j
      let m1 := mulB ej b1
      let m2 := mulB b2 ej
      sumNat n (fun r => if hr : r < n then f2 ⟨r, hr⟩ * m1 ⟨r, hr⟩ + f1 ⟨r, hr⟩ * m2 ⟨r, hr⟩ else 0)

/-- Unit of the trivial extension `B ⋉ D(B)`. -/
def trivExtOne {k : Type} [Field k] {n : ℕ} (oneB : Fin n → k) : Fin (n + n) → k :=
  fun idx =>
    if h : idx.1 < n then oneB ⟨idx.1, h⟩ else 0

/-- Canonical symmetrizing linear form on `B ⋉ D(B)`: evaluates the dual component at `oneB`. -/
def trivExtForm {k : Type} [Field k] {n : ℕ}
    (oneB : Fin n → k) (x : Fin (n + n) → k) : k :=
  sumNat n (fun r => if hr : r < n then oneB ⟨r, hr⟩ * x ⟨n + r, Nat.add_lt_add_left hr n⟩ else 0)

/-- Local symmetric Nakayama algebra `N_{1,2} = k[t]/(t^3)` of Loewy length 3 on `Fin 3 → k`. -/
def nakayama3Mul {k : Type} [Field k] (x y : Fin 3 → k) : Fin 3 → k
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0

def nakayama3One {k : Type} [Field k] : Fin 3 → k
  | 0 => 1
  | 1 => 0
  | 2 => 0

def nakayama3Form {k : Type} [Field k] (x : Fin 3 → k) : k := x 2

/-- 7-dimensional penny-farthing algebra `P_2` with basis
    `0:e1, 1:alpha, 2:alpha^2=beta1*beta2, 3:e2, 4:beta2*beta1, 5:beta1, 6:beta2`. -/
def pennyMul {k : Type} [Field k] (x y : Fin 7 → k) : Fin 7 → k
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 5 * y 6
  | 3 => x 3 * y 3
  | 4 => x 3 * y 4 + x 4 * y 3 + x 6 * y 5
  | 5 => x 0 * y 5 + x 5 * y 3
  | 6 => x 3 * y 6 + x 6 * y 0

def pennyOne {k : Type} [Field k] : Fin 7 → k
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0

def pennyForm {k : Type} [Field k] (x : Fin 7 → k) : k := x 2 + x 4

/-- Hamilton quaternion algebra `H_Q = (-1, -1)_Q` on `Fin 4 → ℚ`. -/
def quatMul (x y : Fin 4 → ℚ) : Fin 4 → ℚ
  | 0 => x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3
  | 1 => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2
  | 2 => x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1
  | 3 => x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0

def quatOne : Fin 4 → ℚ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0

def quatForm (x : Fin 4 → ℚ) : ℚ := x 0

/--
Classification of representation-finite symmetric algebras over arbitrary fields:
1. Over any field `k`, the trivial extension `B ⋉ D(B)` of any `n`-dimensional associative unital algebra `B`
   is a `2n`-dimensional symmetric algebra.
2. Over any field `k`, the local Nakayama algebra `k[t]/(t^3)` (Loewy length 3) and the 7-dimensional
   penny-farthing algebra `P_2` (with orthogonal idempotents `e1, e2` and `dim(e1 P_2 e1) = 3`) are symmetric.
3. Over `ℚ` (a non-algebraically closed field), the 4-dimensional Hamilton quaternion algebra `H_Q` is a
   symmetric division algebra (no zero divisors, no nontrivial idempotents), and its 8-dimensional trivial
   extension `T(H_Q)` is a connected non-commutative symmetric `ℚ`-algebra whose semisimple quotient `H_Q`
   has no nontrivial idempotents.
-/
theorem main :
    (∀ (k : Type) [Field k] (n : ℕ)
       (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (oneB : Fin n → k),
       isAssocUnitalAlg mulB oneB →
       isSymmetricAlg (trivExtMul mulB (stdBasis n)) (trivExtOne oneB) (trivExtForm oneB)) ∧
    (∀ (k : Type) [Field k],
       isSymmetricAlg (@nakayama3Mul k _) (@nakayama3One k _) (@nakayama3Form k _)) ∧
    (∀ (k : Type) [Field k],
       isSymmetricAlg (@pennyMul k _) (@pennyOne k _) (@pennyForm k _) ∧
       let e1 : Fin 7 → k := stdBasis 7 0
       let e2 : Fin 7 → k := stdBasis 7 3
       (∀ i : Fin 7, e1 i + e2 i = pennyOne i) ∧
       pennyMul e1 e1 = e1 ∧ pennyMul e2 e2 = e2 ∧
       pennyMul e1 e2 = (fun _ => 0) ∧ pennyMul e2 e1 = (fun _ => 0)) ∧
    (isSymmetricAlg quatMul quatOne quatForm ∧
     (∀ x y : Fin 4 → ℚ, quatMul x y = (fun _ => 0) → x = (fun _ => 0) ∨ y = (fun _ => 0)) ∧
     (∀ e : Fin 4 → ℚ, quatMul e e = e → e = (fun _ => 0) ∨ e = quatOne) ∧
     isSymmetricAlg (trivExtMul quatMul (stdBasis 4)) (trivExtOne quatOne) (trivExtForm quatOne)) := by
  sorry

end OMA.S_mo_272841
