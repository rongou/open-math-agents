import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_449281

/-- Basis index for the second exterior power `Λ²(ℂ^n)`: ordered pairs `(a, b)` with `a < b`. -/
abbrev Pair2 (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 }

/-- Lexicographic strict order on `Pair2 n`. -/
abbrev Pair2.lt {n : ℕ} (p q : Pair2 n) : Prop :=
  p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧ p.1.2 < q.1.2)

/-- Basis index for `Λ²(Λ²(ℂ^n))`: ordered pairs `(p, q)` of elements of `Pair2 n` with `p < q`. -/
abbrev Ext22Basis (n : ℕ) : Type :=
  { pq : Pair2 n × Pair2 n // Pair2.lt pq.1 pq.2 }

/-- The representation space `Λ²(Λ²(ℂ^n))` in its standard basis `Ext22Basis n`. -/
abbrev Ext22 (n : ℕ) : Type :=
  Ext22Basis n → ℂ

/-- Matrix entry of `Λ²(A)` on `Λ²(ℂ^n)`: the `2 × 2` minor of `A` on rows `p` and columns `q`. -/
def minor2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Pair2 n) : ℂ :=
  A p.1.1 q.1.1 * A p.1.2 q.1.2 - A p.1.1 q.1.2 * A p.1.2 q.1.1

/-- Matrix entry of `Λ²(Λ²(A))` on `Λ²(Λ²(ℂ^n))`: the `2 × 2` minor of `Λ²(A)`. -/
def ext22Matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (P Q : Ext22Basis n) : ℂ :=
  minor2 A P.1.1 Q.1.1 * minor2 A P.1.2 Q.1.2 - minor2 A P.1.1 Q.1.2 * minor2 A P.1.2 Q.1.1

/-- Induced action of `A ∈ M_n(ℂ)` on `Λ²(Λ²(ℂ^n))`. -/
def ext22Act {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Ext22 n) : Ext22 n :=
  fun P => ∑ Q : Ext22Basis n, ext22Matrix A P Q * v Q

/-- Membership in the special unitary group `SU(n)`. -/
def IsSU {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U.conjTranspose * U = 1 ∧ U.det = 1

/-- Coefficient of `e_p` in `e_a ∧ e_b ∈ Λ²(ℂ^n)`. -/
def wedge2Coeff {n : ℕ} (a b : Fin n) (p : Pair2 n) : ℂ :=
  if p.1 = (a, b) then 1 else if p.1 = (b, a) then -1 else 0

/-- Coefficient of `e_P` in `e_p ∧ e_q ∈ Λ²(Λ²(ℂ^n))`. -/
def ext22Coeff {n : ℕ} (p q : Pair2 n) (P : Ext22Basis n) : ℂ :=
  if P.1 = (p, q) then 1 else if P.1 = (q, p) then -1 else 0

/-- Matrix entry of the Lie algebra element `E_{ij} ∈ gl_n(ℂ)` acting on `Λ²(ℂ^n)`. -/
def raisePair {n : ℕ} (i j : Fin n) (p q : Pair2 n) : ℂ :=
  (if q.1.1 = j then wedge2Coeff i q.1.2 p else 0) +
  (if q.1.2 = j then wedge2Coeff q.1.1 i p else 0)

/-- Matrix entry of the Lie algebra element `E_{ij} ∈ gl_n(ℂ)` acting on `Λ²(Λ²(ℂ^n))`. -/
def raiseExt22 {n : ℕ} (i j : Fin n) (P Q : Ext22Basis n) : ℂ :=
  (∑ p : Pair2 n, raisePair i j p Q.1.1 * ext22Coeff p Q.1.2 P) +
  (∑ p : Pair2 n, raisePair i j p Q.1.2 * ext22Coeff Q.1.1 p P)

/-- Infinitesimal action of `E_{ij} ∈ sl_n(ℂ)` on `Λ²(Λ²(ℂ^n))`. -/
def raiseAct {n : ℕ} (i j : Fin n) (v : Ext22 n) : Ext22 n :=
  fun P => ∑ Q : Ext22Basis n, raiseExt22 i j P Q * v Q

/-- The unique highest-weight basis element `(e_0 ∧ e_1) ∧ (e_0 ∧ e_2)` of `Λ²(Λ²(ℂ^n))` for `n ≥ 3`,
having weight `(2, 1, 1, 0, ..., 0)` (which is `η_1 + η_3` for `n ≥ 4`, and `η_1` modulo `det` for `n = 3`). -/
def hwBasis (n : ℕ) (hn : 3 ≤ n) : Ext22Basis n :=
  ⟨(⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩,
    ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩),
   Or.inr ⟨rfl, by simp [Fin.lt_def]⟩⟩

/-- Semistandard Young tableaux of partition shape `(2, 1, 1)` with entries in `Fin n`:
row 1 is `(a, b)` and column 1 is `(a, c, d)` with `a ≤ b` and `a < c < d`. -/
abbrev SSYT211 (n : ℕ) : Type :=
  { t : Fin n × Fin n × Fin n × Fin n // t.1 ≤ t.2.1 ∧ t.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 }

/-- Elementary symmetric polynomial `e_k(x_0, ..., x_{n-1})`. -/
def elemSymm {R : Type} [CommRing R] {n : ℕ} (k : ℕ) (x : Fin n → R) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i

/-- Formal character (plethysm `e_2[e_2]`) of `Λ²(Λ²(ℂ^n))`. -/
def ext22Char {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ P : Ext22Basis n, x P.1.1.1.1 * x P.1.1.1.2 * x P.1.2.1.1 * x P.1.2.1.2

/-- Schur polynomial `s_{(2, 1, 1)}(x_0, ..., x_{n-1})` defined via semistandard Young tableaux. -/
def schur211 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ t : SSYT211 n, x t.1.1 * x t.1.2.1 * x t.1.2.2.1 * x t.1.2.2.2

/-- Complete branching law and fixed-point analysis for the representation
`π_{ω_2} ∘ ρ : SU(n) → GL(Λ²(Λ²(ℂ^n)))`:
1. For every `n`, the representation `Λ²(Λ²(ℂ^n))` of `SU(n)` has no nonzero fixed vector.
2. Its dimension satisfies `8 · dim = (n + 1)n(n - 1)(n - 2)` and equals the number of
   semistandard Young tableaux of shape `(2, 1, 1)` with entries in `{1, ..., n}`.
3. Its formal character `e_2[e_2]` (which equals the trace of `Λ²(Λ²(diag(d)))` on the
   maximal torus) coincides with the irreducible Schur polynomial `s_{(2, 1, 1)}` and the
   Jacobi-Trudi identity `e_1 · e_3 - e_4` over every commutative ring `R`.
4. For every `n ≥ 3`, the space of highest-weight vectors (annihilated by all raising
   operators `E_{ij}`, `i < j`) is 1-dimensional, spanned by `(e_0 ∧ e_1) ∧ (e_0 ∧ e_2)` of
   weight `(2, 1, 1, 0, ..., 0)` (`η_1 + η_3` for `n ≥ 4`), establishing that
   `Λ²(Λ²(ℂ^n)) ≅ V_{(2, 1, 1)}` is irreducible. -/
theorem main :
    ∀ (n : ℕ),
      -- (1) No nonzero SU(n)-fixed vectors
      (∀ v : Ext22 n, (∀ U : Matrix (Fin n) (Fin n) ℂ, IsSU U → ext22Act U v = v) → v = 0) ∧
      -- (2a) Exact dimension & SSYT((2,1,1), n) cardinality
      (8 * Fintype.card (Ext22Basis n) = (n + 1) * n * (n - 1) * (n - 2) ∧
       Fintype.card (Ext22Basis n) = Fintype.card (SSYT211 n)) ∧
      -- (2b) Character / plethysm identity e_2[e_2] = s_{(2,1,1)} = e_1 e_3 - e_4 and torus trace
      ((∀ (R : Type) [CommRing R] (x : Fin n → R),
          ext22Char x = schur211 x ∧
          ext22Char x = elemSymm 1 x * elemSymm 3 x - elemSymm 4 x) ∧
       (∀ d : Fin n → ℂ,
          ∑ P : Ext22Basis n, ext22Matrix (Matrix.diagonal d) P P = ext22Char d)) ∧
      -- (2c) Unique highest-weight line for n ≥ 3 (irreducibility, weight (2,1,1,0,...,0))
      (∀ hn : 3 ≤ n,
        (∀ v : Ext22 n,
          (∀ i j : Fin n, i < j → raiseAct i j v = 0) ↔
            ∃ c : ℂ, v = fun P => if P = hwBasis n hn then c else 0) ∧
        (∀ d : Fin n → ℂ,
          ext22Act (Matrix.diagonal d) (fun P => if P = hwBasis n hn then 1 else 0) =
            fun P => if P = hwBasis n hn then d ⟨0, by omega⟩ ^ 2 * d ⟨1, by omega⟩ * d ⟨2, by omega⟩ else 0)) := by
  sorry

end OMA.S_mo_449281
