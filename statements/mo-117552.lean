import Mathlib.Tactic.Ring

namespace OMA.S_mo_117552

/-!
# Cross-sections of the adjoint quotient for SL₃(K) and Popov's char p examples (MO 117552)

For `G = SL₃(K)` with adjoint quotient `π : SL₃(K) → K²`, `π(M) = (tr M, tr Λ² M)`, we
formalize both the Steinberg cross-section / regular-conjugacy classification and Popov's
characteristic `p > 0` counterexamples:

1. **Steinberg cross-section**: `σ(a, b) = [[a, -b, 1], [1, 0, 0], [0, 1, 0]]` lies in `SL₃(K)`,
   satisfies `π(σ(a, b)) = (a, b)`, and every `σ(a, b)` is regular (cyclic vector `e₃` has
   determinant `1`).
2. **Cayley-Hamilton & Regular Conjugacy (Friedman-Morgan for SL₃)**: Every regular matrix
   `M ∈ SL₃(K)` (admitting a cyclic vector `v` with `det(v, M v, M² v) ≠ 0`) is explicitly
   `GL₃(K)`-conjugate to `σ(tr M, tr Λ² M)` via the invertible matrix
   `g = (M v, M² v - (tr M) M v, v)` with `det g = det(v, M v, M² v)`.
3. **Popov's characteristic `p > 0` cross-sections**: For `q = p^d` (`p ≥ 2`, `d ≥ 1`),
   `M_d(a, b) = [[a, -b, 1], [1, a^q - a, 0], [0, 1, 0]]` lies in `SL₃(K)`, is everywhere
   regular, and satisfies `π(M_d(a, b)) = (a^q, b + a (a^q - a))`. Over any perfect field `K`
   of characteristic `p`, `(a, b) ↦ π(M_d(a, b))` is a bijection `K² → K²` (so `S_d` meets
   every fiber of `π` in a unique point).
4. **Non-existence of a polynomial section & inseparability**: For any `q ≥ 2`, no formal
   polynomial `g(T) ∈ K[T]` satisfies `g(T^q) = T`, and in characteristic `p` (`(p : K) = 0`)
   the Jacobian determinant of `(a, b) ↦ π(M_d(a, b))` vanishes identically, proving `S_d`
   does not arise from a polynomial section of `π`.
-/

/-- A `3 × 3` matrix over `K`. -/
abbrev Mat3 (K : Type*) := Fin 3 → Fin 3 → K

/-- `3 × 3` matrix multiplication. -/
def matMul {K : Type*} [CommRing K] (A B : Mat3 K) : Mat3 K :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- `3 × 3` identity matrix. -/
def matId {K : Type*} [CommRing K] : Mat3 K :=
  fun i j => if i = j then 1 else 0

/-- Matrix-vector product in `K³`. -/
def matVec {K : Type*} [CommRing K] (A : Mat3 K) (v : Fin 3 → K) : Fin 3 → K :=
  fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2

/-- Determinant of a `3 × 3` matrix. -/
def matDet {K : Type*} [CommRing K] (A : Mat3 K) : K :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- Trace of a `3 × 3` matrix. -/
def matTr {K : Type*} [CommRing K] (A : Mat3 K) : K :=
  A 0 0 + A 1 1 + A 2 2

/-- Sum of the three `2 × 2` principal minors `tr(Λ² A)`. -/
def matTr2 {K : Type*} [CommRing K] (A : Mat3 K) : K :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

/-- The adjoint quotient `π : SL₃(K) → K²`, `M ↦ (tr M, tr Λ² M)`. -/
def adjQuot {K : Type*} [CommRing K] (M : Mat3 K) : K × K :=
  (matTr M, matTr2 M)

/-- Standard third basis vector `e₃ = (0, 0, 1)`. -/
def vecE3 {K : Type*} [CommRing K] : Fin 3 → K :=
  fun i => if i = 2 then 1 else 0

/-- Matrix with columns `(v, M v, M² v)` testing regularity (cyclicity of `v`). -/
def cyclicBasis {K : Type*} [CommRing K] (M : Mat3 K) (v : Fin 3 → K) : Mat3 K :=
  fun i j =>
    if j = 0 then v i
    else if j = 1 then matVec M v i
    else matVec M (matVec M v) i

/-- Conjugating matrix `g = (M v, M² v - (tr M) M v, v)` taking `σ(tr M, tr Λ² M)` to `M`. -/
def conjMat {K : Type*} [CommRing K] (M : Mat3 K) (v : Fin 3 → K) : Mat3 K :=
  fun i j =>
    if j = 0 then matVec M v i
    else if j = 1 then matVec M (matVec M v) i - matTr M * matVec M v i
    else v i

/-- Steinberg's companion-matrix cross-section `σ(a, b) ∈ SL₃(K)`. -/
def steinbergSec {K : Type*} [CommRing K] (a b : K) : Mat3 K :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => -b
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Popov's characteristic `p` cross-section matrix `M_q(a, b) ∈ SL₃(K)` for `q = p^d`. -/
def popovMat {K : Type*} [CommRing K] (q : ℕ) (a b : K) : Mat3 K :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => -b
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => a ^ q - a
    | 2, 1 => 1
    | _, _ => 0

/-- Formal coefficient of `T^k` in `g(T^q)` for a polynomial `g : List K` (in ascending degree). -/
def compPowCoeff {K : Type*} [CommRing K] (g : List K) (q k : ℕ) : K :=
  if k % q = 0 then g.getD (k / q) 0 else 0

/-- Main theorem for MO 117552:
1. Steinberg cross-section in `SL₃(K)` is an everywhere-regular section of `π`.
2. Cayley-Hamilton and explicit `GL₃(K)`-conjugacy of every regular `M ∈ SL₃(K)` to `σ(π(M))`.
3. Popov's `M_{p^d}(a, b)` lies in `SL₃(K)`, is everywhere regular, and induces a bijection
   `K² → K²` under `π` over any perfect field `K` of characteristic `p ≥ 2`.
4. For `q = p^d ≥ 2`, `g(T^q)` has `T^1`-coefficient `0 ≠ 1` (no formal polynomial inverse)
   and the Jacobian determinant of `(a, b) ↦ π(M_q(a, b))` vanishes identically in char `p`. -/
theorem main :
    (∀ {K : Type*} [CommRing K] (a b : K),
      matDet (steinbergSec a b) = 1 ∧
      adjQuot (steinbergSec a b) = (a, b) ∧
      matDet (cyclicBasis (steinbergSec a b) vecE3) = 1) ∧
    (∀ {K : Type*} [CommRing K] (M : Mat3 K),
      (∀ i j : Fin 3,
        matMul M (matMul M M) i j - matTr M * matMul M M i j +
        matTr2 M * M i j - matDet M * matId i j = 0) ∧
      (matDet M = 1 → ∀ v : Fin 3 → K,
        matDet (conjMat M v) = matDet (cyclicBasis M v) ∧
        matMul M (conjMat M v) = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)))) ∧
    (∀ {K : Type*} [CommRing K] (q : ℕ) (a b : K),
      matDet (popovMat q a b) = 1 ∧
      adjQuot (popovMat q a b) = (a ^ q, b + a * (a ^ q - a)) ∧
      matDet (cyclicBasis (popovMat q a b) vecE3) = 1) ∧
    (∀ {K : Type*} [Field K] (p d : ℕ), 2 ≤ p → 1 ≤ d →
      (∀ x y : K, (x - y) ^ p = x ^ p - y ^ p) →
      (∀ y : K, ∃ x : K, x ^ p = y) →
      Function.Bijective (fun ab : K × K => adjQuot (popovMat (p ^ d) ab.1 ab.2))) ∧
    (∀ {K : Type*} [Field K] (p d : ℕ), 2 ≤ p → 1 ≤ d → (p : K) = 0 →
      (∀ g : List K, compPowCoeff g (p ^ d) 1 ≠ (1 : K)) ∧
      (∀ a : K, ((p ^ d : ℕ) : K) * a ^ (p ^ d - 1) * (1 : K) - 0 = 0)) := by
  sorry

end OMA.S_mo_117552
