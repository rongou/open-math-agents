import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Decision Problem for the Integer Matrix Equation `A X + B Y = C` with Unimodular `X`

Given integer matrices `A ∈ M_{l × m}(ℤ)`, `B ∈ M_{l × n}(ℤ)`, and `C ∈ M_{l × m}(ℤ)`,
we formalize the complete decision procedure for deciding whether there exist a unimodular
integer matrix `X ∈ GL_m(ℤ)` (`det X = ±1`) and an integer matrix `Y ∈ M_{n × m}(ℤ)` such
that `A * X + B * Y = C`:

1. **Integer Matrix Diagonalization**: Every integer matrix `M ∈ M_{p × q}(ℤ)` can be
   transformed by unimodular row and column operations `U * M * V` into diagonal form with
   positive entries in the first `k` diagonal positions and zeros elsewhere.
2. **Unimodular Lifting**: For every `m : ℕ` and positive modulus `d : ℕ`, reduction modulo `d`
   maps unimodular matrices in `M_{m × m}(ℤ)` surjectively onto matrices in `M_{m × m}(ZMod d)`
   with determinant `±1`.
3. **Finite-Modulus Reduction**: For any diagonalization `U * B * V` of `B`, any positive
   common multiple `d` of its nonzero diagonal entries, any diagonalization `P * A₀ * Q` of
   the zero-row block `A₀` of `U * A`, and any diagonalization `U_R * R * V_R` of the resulting
   quotient block `R`, solvability of `A * X + B * Y = C` with unimodular `X` is equivalent to
   exact row-divisibility, primitivity of `R`, and a finite search over `(ZMod d)`.
-/

namespace OMA.S_mo_60793

/-- A square matrix over a commutative ring is unimodular if its determinant is `1` or `-1`. -/
def IsUnimodular {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  M.det = 1 ∨ M.det = -1

/-- An integer matrix `D ∈ M_{p × q}(ℤ)` is in diagonal form of rank `k` if `k ≤ p`, `k ≤ q`,
all off-diagonal entries vanish, the first `k` diagonal entries are strictly positive, and the
remaining diagonal entries vanish. -/
def IsDiagForm {p q : ℕ} (D : Matrix (Fin p) (Fin q) ℤ) (k : ℕ) : Prop :=
  k ≤ p ∧ k ≤ q ∧
  (∀ i : Fin p, ∀ j : Fin q, i.val ≠ j.val → D i j = 0) ∧
  (∀ i : Fin p, ∀ j : Fin q, i.val = j.val →
    (i.val < k → 0 < D i j) ∧ (k ≤ i.val → D i j = 0))

/-- The bottom `l - k` rows of an `l × m` integer matrix. -/
def botRows {l m : ℕ} (k : ℕ) (M : Matrix (Fin l) (Fin m) ℤ) :
    Matrix (Fin (l - k)) (Fin m) ℤ :=
  fun i j => M ⟨k + i.val, by omega⟩ j

/-- Entrywise integer division of the first `r` rows of `M` by the first `r` diagonal entries
of `S`. -/
def quotRows {l0 m r : ℕ} (hr1 : r ≤ l0) (hr2 : r ≤ m)
    (S M : Matrix (Fin l0) (Fin m) ℤ) : Matrix (Fin r) (Fin m) ℤ :=
  fun i j =>
    M ⟨i.val, lt_of_lt_of_le i.isLt hr1⟩ j /
      S ⟨i.val, lt_of_lt_of_le i.isLt hr1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hr2⟩

/-- Block diagonal matrix `diag(M, I_{m - r})` of size `m × m`. -/
def blockDiagId {m r : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin r) (Fin r) R) : Matrix (Fin m) (Fin m) R :=
  fun i j =>
    if hi : i.val < r then
      if hj : j.val < r then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Block lower-triangular matrix `[[I_r, 0], [W, Z]]` of size `m × m`. -/
def blockLower {m r : ℕ} {R : Type*} [Zero R] [One R]
    (W : Matrix (Fin (m - r)) (Fin r) R)
    (Z : Matrix (Fin (m - r)) (Fin (m - r)) R) : Matrix (Fin m) (Fin m) R :=
  fun i j =>
    if hi : i.val < r then
      if i = j then 1 else 0
    else
      if hj : j.val < r then W ⟨i.val - r, by omega⟩ ⟨j.val, hj⟩
      else Z ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩

/-- Complete decision characterization for the existence of a unimodular integer matrix `X`
and an integer matrix `Y` satisfying `A * X + B * Y = C`. -/
theorem main :
    (∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
      ∃ (U : Matrix (Fin p) (Fin p) ℤ) (V : Matrix (Fin q) (Fin q) ℤ) (k : ℕ),
        IsUnimodular U ∧ IsUnimodular V ∧ IsDiagForm (U * M * V) k) ∧
    (∀ (m d : ℕ), 0 < d →
      ∀ (Xbar : Matrix (Fin m) (Fin m) (ZMod d)), IsUnimodular Xbar →
        ∃ (X : Matrix (Fin m) (Fin m) ℤ),
          IsUnimodular X ∧ X.map (Int.cast : ℤ → ZMod d) = Xbar) ∧
    (∀ (l m n : ℕ)
      (A : Matrix (Fin l) (Fin m) ℤ)
      (B : Matrix (Fin l) (Fin n) ℤ)
      (C : Matrix (Fin l) (Fin m) ℤ)
      (U : Matrix (Fin l) (Fin l) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) (k : ℕ),
      IsUnimodular U → IsUnimodular V →
      ∀ (hD : IsDiagForm (U * B * V) k) (d : ℕ), 0 < d →
      (∀ (i : Fin l) (hi : i.val < k),
        (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ (d : ℤ)) →
      ∀ (P : Matrix (Fin (l - k)) (Fin (l - k)) ℤ) (Q : Matrix (Fin m) (Fin m) ℤ) (r : ℕ),
      IsUnimodular P → IsUnimodular Q →
      ∀ (hS : IsDiagForm (P * botRows k (U * A) * Q) r)
        (U_R U_R_inv : Matrix (Fin r) (Fin r) ℤ)
        (V_R V_R_inv : Matrix (Fin m) (Fin m) ℤ) (r' : ℕ),
      U_R * U_R_inv = 1 → U_R_inv * U_R = 1 →
      V_R * V_R_inv = 1 → V_R_inv * V_R = 1 →
      IsDiagForm
        (U_R * quotRows hS.1 hS.2.1 (P * botRows k (U * A) * Q) (P * botRows k (U * C)) * V_R)
        r' →
      ((∃ (X : Matrix (Fin m) (Fin m) ℤ),
          IsUnimodular X ∧ ∃ (Y : Matrix (Fin n) (Fin m) ℤ), A * X + B * Y = C) ↔
        (∀ (i : Fin (l - k)) (j : Fin m), r ≤ i.val → (P * botRows k (U * C)) i j = 0) ∧
        (∀ (i : Fin r) (j : Fin m),
          (P * botRows k (U * A) * Q)
            ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ ∣
            (P * botRows k (U * C)) ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ j) ∧
        (r' = r ∧ ∀ (i : Fin r),
          (U_R * quotRows hS.1 hS.2.1 (P * botRows k (U * A) * Q) (P * botRows k (U * C)) * V_R)
            i ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ = 1) ∧
        (∃ (W : Matrix (Fin (m - r)) (Fin r) (ZMod d))
           (Z : Matrix (Fin (m - r)) (Fin (m - r)) (ZMod d)),
          IsUnimodular Z ∧
          let Xbar : Matrix (Fin m) (Fin m) (ZMod d) :=
            Q.map (Int.cast : ℤ → ZMod d) *
            blockDiagId (U_R_inv.map (Int.cast : ℤ → ZMod d)) *
            blockLower W Z *
            V_R_inv.map (Int.cast : ℤ → ZMod d)
          let Xlift : Matrix (Fin m) (Fin m) ℤ := Xbar.map (fun z => (z.val : ℤ))
          ∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
            (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣
              ((U * A * Xlift) i j - (U * C) i j)))) := by
  sorry

end OMA.S_mo_60793
