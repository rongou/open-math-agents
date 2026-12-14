import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_420541

-- ============================================================================
-- Part 1: Concrete Matrices, Nilpotency, Borel Coincidence, and s-Step Obstruction
-- ============================================================================

def finSum {R : Type} [CommRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩

def matVec {R : Type} [CommRing R] {n : Nat} (A : Fin n → Fin n → R) (v : Fin n → R) : Fin n → R :=
  fun i => finSum n (fun j => A i j * v j)

def matMul {R : Type} [CommRing R] {n : Nat} (A B : Fin n → Fin n → R) : Fin n → Fin n → R :=
  fun i k => finSum n (fun j => A i j * B j k)

def matId (R : Type) [CommRing R] (n : Nat) : Fin n → Fin n → R :=
  fun i j => if i = j then 1 else 0

def matPow {R : Type} [CommRing R] {n : Nat} (A : Fin n → Fin n → R) : Nat → Fin n → Fin n → R
  | 0 => matId R n
  | m + 1 => matMul (matPow A m) A

def IsUpperTri {R : Type} [CommRing R] {n : Nat} (A : Fin n → Fin n → R) : Prop :=
  ∀ i j : Fin n, j.val < i.val → A i j = 0

def IsStrictlyUpperTri {R : Type} [CommRing R] {n : Nat} (A : Fin n → Fin n → R) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → A i j = 0

-- s-step partial flag 0 = V_0 <= V_1 <= ... <= V_s = R^n
def IsPartialFlag {R : Type} [CommRing R] {n s : Nat} (V : Fin (s + 1) → (Fin n → R) → Prop) : Prop :=
  (∀ v, V ⟨0, by omega⟩ v ↔ ∀ i, v i = 0) ∧
  (∀ v, V ⟨s, by omega⟩ v) ∧
  (∀ k : Fin s, ∀ v, V ⟨k.val, by omega⟩ v → V ⟨k.val + 1, by omega⟩ v)

-- Type-1 parabolic Springer fiber P_{u,1}: g^{-1} N g in u_P, i.e. N(V_{k+1}) <= V_k
def InFlagFiber1 {R : Type} [CommRing R] {n s : Nat}
    (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop) : Prop :=
  ∀ k : Fin s, ∀ v, V ⟨k.val + 1, by omega⟩ v → V ⟨k.val, by omega⟩ (matVec N v)

-- Type-2 parabolic Springer fiber P_{u,2}: g^{-1} N g in p_uni, i.e. N(V_k) <= V_k
def InFlagFiber2 {R : Type} [CommRing R] {n s : Nat}
    (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop) : Prop :=
  ∀ k : Fin (s + 1), ∀ v, V k v → V k (matVec N v)

-- ============================================================================
-- Part 2: Maximal Parabolic P_{(k, n-k)} and Regular Jordan Block Separation
-- ============================================================================

def jordanBlock (R : Type) [CommRing R] (n : Nat) : Fin n → Fin n → R :=
  fun i j => if i.val + 1 = j.val then 1 else 0

def stdSubspace {R : Type} [CommRing R] (n k : Nat) (v : Fin n → R) : Prop :=
  ∀ i : Fin n, k ≤ i.val → v i = 0

-- Maximal parabolic P_{(k, n-k)} 2-step flag 0 <= W <= R^n
def maxParabolicFlag {R : Type} [CommRing R] {n : Nat} (W : (Fin n → R) → Prop) :
    Fin 3 → (Fin n → R) → Prop
  | ⟨0, _⟩ => fun v => ∀ i, v i = 0
  | ⟨1, _⟩ => W
  | ⟨2, _⟩ => fun _ => True

-- ============================================================================
-- Part 3: Gaussian q-Binomial Coefficients and Exact F_q-Point Counts on GL_3(F_q)/P_{(1,2)}
-- ============================================================================

def qBinom (q : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

def IsNormLine3 {R : Type} [CommRing R] (v : Fin 3 → R) : Prop :=
  v ⟨0, by omega⟩ = 1 ∨
  (v ⟨0, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ = 1) ∨
  (v ⟨0, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ = 0 ∧ v ⟨2, by omega⟩ = 1)

def zeroMat3 (R : Type) [CommRing R] : Fin 3 → Fin 3 → R :=
  fun _ _ => 0

def elemE01 (R : Type) [CommRing R] : Fin 3 → Fin 3 → R :=
  fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0

-- Concrete P_{(1,2)} Springer fiber conditions on a line L = span(v) in R^3
def InLineFiber1 {R : Type} [CommRing R] (N : Fin 3 → Fin 3 → R) (v : Fin 3 → R) : Prop :=
  (∀ i, matVec N v i = 0) ∧ (∀ w : Fin 3 → R, ∃ c : R, ∀ i, matVec N w i = c * v i)

def InLineFiber2 {R : Type} [CommRing R] (N : Fin 3 → Fin 3 → R) (v : Fin 3 → R) : Prop :=
  ∃ c : R, ∀ i, matVec N v i = c * v i

def IsFieldRing (R : Type) [CommRing R] : Prop :=
  (1 : R) ≠ 0 ∧ ∀ x : R, x = 0 ∨ ∃ y : R, x * y = 1

-- Exact enumeration predicate: L is a duplicate-free complete list of all normalized lines satisfying P
def ExactLineCount {q : Nat} [CommRing (Fin q)] (P : (Fin 3 → Fin q) → Prop) (cnt : Nat) : Prop :=
  ∃ L : List (Fin 3 → Fin q),
    L.length = cnt ∧
    L.Pairwise (· ≠ ·) ∧
    (∀ v : Fin 3 → Fin q, v ∈ L ↔ (IsNormLine3 v ∧ P v))

-- ============================================================================
-- Main Theorem: Parabolic Springer Fibers P_{x,1} vs P_{x,2} and F_q-Point Counts (mo-420541)
-- ============================================================================

theorem main :
    -- Part 1: Inclusion, s-step nilpotency obstruction, and Borel coincidence (P = B)
    (∀ (R : Type) [CommRing R],
      (1 : R) ≠ 0 → (∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) →
      -- (1a) P_{u,1} is always contained in P_{u,2}
      (∀ (n s : Nat) (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop),
        IsPartialFlag V → InFlagFiber1 N V → InFlagFiber2 N V) ∧
      -- (1b) s-step obstruction: P_{u,1} != empty forces N^s = 0
      (∀ (n s : Nat) (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop),
        IsPartialFlag V → InFlagFiber1 N V → ∀ v i, matVec (matPow N s) v i = 0) ∧
      -- (1c) Borel coincidence: for upper-triangular nilpotent N, N in b iff N in u_B
      (∀ (n m : Nat) (N : Fin n → Fin n → R),
        IsUpperTri N → (∀ i j, matPow N m i j = 0) → IsStrictlyUpperTri N)) ∧
    -- Part 2: Maximal parabolic P_{(k, n-k)} characterization & Jordan block separation (n >= 3)
    (∀ (R : Type) [CommRing R],
      (1 : R) ≠ 0 →
      -- (2a) W in P_{u,1} iff im(N) <= W <= ker(N), which forces N^2 = 0
      (∀ (n : Nat) (N : Fin n → Fin n → R) (W : (Fin n → R) → Prop),
        InFlagFiber1 N (maxParabolicFlag W) ↔
          ((∀ v, W v → ∀ i, matVec N v i = 0) ∧ (∀ w, W (matVec N w)))) ∧
      -- (2b) For regular Jordan block J_n (n >= 3): P_{I+J_n, 1} = empty, while stdSubspace in P_{I+J_n, 2}
      (∀ (n k : Nat), 3 ≤ n →
        (∀ W : (Fin n → R) → Prop, ¬ InFlagFiber1 (jordanBlock R n) (maxParabolicFlag W)) ∧
        InFlagFiber2 (jordanBlock R n) (maxParabolicFlag (stdSubspace n k)))) ∧
    -- Part 3: Exact F_q-point counts & q-binomial formulas on GL_3(F_q) / P_{(1,2)}
    (∀ (q : Nat) [CommRing (Fin q)],
      IsFieldRing (Fin q) →
      -- (3a) Partition (1,1,1) (N = 0): |P_{I,1}| = |P_{I,2}| = [3 choose 1]_q = q^2 + q + 1
      qBinom q 3 1 = q * q + q + 1 ∧
      qBinom q 2 1 = q + 1 ∧
      qBinom q 1 0 = 1 ∧
      ExactLineCount (InLineFiber1 (zeroMat3 (Fin q))) (qBinom q 3 1) ∧
      ExactLineCount (InLineFiber2 (zeroMat3 (Fin q))) (qBinom q 3 1) ∧
      -- (3b) Partition (2,1) (N = E_{0,1}, rank 1, N^2 = 0): |P_{u,1}| = [1 choose 0]_q = 1 < q + 1 = [2 choose 1]_q = |P_{u,2}|
      ExactLineCount (InLineFiber1 (elemE01 (Fin q))) (qBinom q 1 0) ∧
      ExactLineCount (InLineFiber2 (elemE01 (Fin q))) (qBinom q 2 1) ∧
      -- (3c) Partition (3) (N = J_3, regular, J_3^2 != 0): |P_{u,1}| = 0 while |P_{u,2}| = 1
      ExactLineCount (InLineFiber1 (jordanBlock (Fin q) 3)) 0 ∧
      ExactLineCount (InLineFiber2 (jordanBlock (Fin q) 3)) 1) ∧
    -- Part 4: Concrete finite field witness F_2 (q = 2, giving counts (7,7), (1,3), (0,1))
    (∃ (_ : CommRing (Fin 2)),
      IsFieldRing (Fin 2) ∧
      qBinom 2 3 1 = 7 ∧ qBinom 2 2 1 = 3 ∧ qBinom 2 1 0 = 1) := by
  sorry

end OMA.S_mo_420541
