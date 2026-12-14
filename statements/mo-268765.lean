import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gaussian Decomposition in the Polynomial Loop Group (mo-268765)

Formalizes the algebraic characterization of the Gaussian decomposition open cell
`G^min_0 = U^- · B^min` in the polynomial loop group `SL_n(F[t, t⁻¹])` (affine type `A_{n-1}^{(1)}`),
answering both questions of MathOverflow 268765:
1. Filtration compatibility of the degree-bounded pieces `SL_n(F[t, t⁻¹])_{≤ d}` under
   multiplication and inversion (via adjugate), plus exhaustiveness.
2. Exact criteria for membership in `U^- · B^min`:
   - uniqueness of Gaussian decomposition (`U^- ∩ B^min = {1}`);
   - exact Birkhoff Toeplitz criterion (`M ∈ G^- · G^+ ↔ T_+(M)` is bijective);
   - two-stage Birkhoff + classical leading principal minor criterion for `U^- · B^min`;
   - exact affine fundamental-weight half-line projection criterion
     (`M ∈ U^- · B^min ↔ ∀ k ≤ n, T_k(M)` is bijective);
   - faithful `n`-periodic `ℤ × ℤ` matrix embedding characterizing `B^min` as upper triangular
     and `U^-` as unit lower triangular;
   - explicit `SL_2(F[t, t⁻¹])` witnesses separating `U^- · B^min`, `(G^- · G^+) \ (U^- · B^min)`,
     and `SL_2(F[t, t⁻¹]) \ (G^- · G^+)`.
-/

namespace OMA.S_mo_268765

open LaurentPolynomial

noncomputable section Definitions

variable {F : Type} [Field F] {n : ℕ}

/-- A loop matrix has entries in `F[t]` (no strictly negative powers of `t`). -/
def isPosLoop (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  ∀ i j : Fin n, ∀ k : ℤ, k < 0 → (M i j).coeff k = 0

/-- A loop matrix has entries in `F[t⁻¹]` (no strictly positive powers of `t`). -/
def isNegLoop (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  ∀ i j : Fin n, ∀ k : ℤ, 0 < k → (M i j).coeff k = 0

/-- Constant-term matrix (`t^0` coefficient of each entry). -/
def evalZero (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Matrix (Fin n) (Fin n) F :=
  fun i j => (M i j).coeff 0

/-- A constant matrix over `F` is upper triangular. -/
def isUpperTri (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, j < i → A i j = 0

/-- A constant matrix over `F` is lower triangular with `1`s on the main diagonal. -/
def isUnitLowerTri (A : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, i < j → A i j = 0) ∧ (∀ i : Fin n, A i i = 1)

/-- The positive Iwahori subgroup `B^min = {M ∈ SL_n(F[t]) : M(0) is upper triangular}`. -/
def inBMin (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  M.det = 1 ∧ isPosLoop M ∧ isUpperTri (evalZero M)

/-- The opposite pro-unipotent subgroup
`U^- = {M ∈ SL_n(F[t⁻¹]) : M(∞) is unit lower triangular}`. -/
def inUMinus (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  M.det = 1 ∧ isNegLoop M ∧ isUnitLowerTri (evalZero M)

/-- The strictly negative Birkhoff subgroup `G^- = {M ∈ SL_n(F[t⁻¹]) : M(∞) = I_n}`. -/
def inGMinus (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  M.det = 1 ∧ isNegLoop M ∧ evalZero M = 1

/-- The positive Birkhoff subgroup `G^+ = SL_n(F[t])`. -/
def inGPlus (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  M.det = 1 ∧ isPosLoop M

/-- The `d`-th filtration piece of `SL_n(F[t, t⁻¹])`: matrices of determinant `1` whose entries
are supported in Laurent degrees `[-d, d]`. -/
def inFiltration (d : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  M.det = 1 ∧ ∀ i j : Fin n, ∀ k : ℤ, (d : ℤ) < |k| → (M i j).coeff k = 0

/-- The leading `(k + 1) × (k + 1)` principal submatrix of `A : Matrix (Fin n) (Fin n) F`. -/
def leadingSubmatrix (A : Matrix (Fin n) (Fin n) F) (k : Fin n) :
    Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) F :=
  A.submatrix (Fin.castLE (Nat.succ_le_of_lt k.isLt)) (Fin.castLE (Nat.succ_le_of_lt k.isLt))

/-- Non-negative Laurent vectors `V_+ = F[t]^n`. -/
abbrev PosVec (F : Type) [Field F] (n : ℕ) : Type :=
  {v : Fin n → LaurentPolynomial F // ∀ i : Fin n, ∀ m : ℤ, m < 0 → (v i).coeff m = 0}

/-- Projection of a Laurent polynomial onto non-negative powers `F[t]`. -/
def truncPos (p : LaurentPolynomial F) : LaurentPolynomial F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun m : ℤ => 0 ≤ m) p.coeff)

/-- Block Toeplitz operator `T_+(M) : V_+ → V_+`, `v ↦ P_+(M v)`. -/
def toeplitzPos (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) :
    PosVec F n → PosVec F n :=
  fun v =>
    ⟨fun i => truncPos (M.mulVec v.1 i), fun i m hm => by
      change (Finsupp.filter (fun r : ℤ => 0 ≤ r) (M.mulVec v.1 i).coeff) m = 0
      rw [Finsupp.filter_apply]
      exact if_neg (not_le.mpr hm)⟩

/-- The `k`-th affine Iwahori half-space
`W_k = {v ∈ F[t]^n : v(0)_i = 0 for all i ≥ k}`. -/
abbrev IwahoriVec (F : Type) [Field F] (n k : ℕ) : Type :=
  {v : Fin n → LaurentPolynomial F //
    (∀ i : Fin n, ∀ m : ℤ, m < 0 → (v i).coeff m = 0) ∧
    (∀ i : Fin n, k ≤ i.val → (v i).coeff 0 = 0)}

/-- Projection of a Laurent polynomial onto strictly positive powers `t F[t]`. -/
def truncStrictPos (p : LaurentPolynomial F) : LaurentPolynomial F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun m : ℤ => 0 < m) p.coeff)

/-- The `k`-th affine fundamental-weight half-line projection operator
`T_k(M) : W_k → W_k`, `v ↦ P_{W_k}(M v)`. -/
def toeplitzW (k : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) :
    IwahoriVec F n k → IwahoriVec F n k :=
  fun v =>
    ⟨fun i => if i.val < k then truncPos (M.mulVec v.1 i) else truncStrictPos (M.mulVec v.1 i),
     ⟨fun i m hm => by
        dsimp only
        by_cases hi : i.val < k
        · rw [if_pos hi]
          change (Finsupp.filter (fun r : ℤ => 0 ≤ r) (M.mulVec v.1 i).coeff) m = 0
          rw [Finsupp.filter_apply]
          exact if_neg (not_le.mpr hm)
        · rw [if_neg hi]
          change (Finsupp.filter (fun r : ℤ => 0 < r) (M.mulVec v.1 i).coeff) m = 0
          rw [Finsupp.filter_apply]
          exact if_neg (not_lt.mpr (le_of_lt hm)),
      fun i hi => by
        dsimp only
        rw [if_neg (not_lt.mpr hi)]
        change (Finsupp.filter (fun r : ℤ => 0 < r) (M.mulVec v.1 i).coeff) 0 = 0
        rw [Finsupp.filter_apply]
        exact if_neg (lt_irrefl 0)⟩⟩

/-- Infinite `n`-periodic `ℤ × ℤ` matrix associated to `M ∈ Mat_n(F[t, t⁻¹])`:
`(toPeriodic hn M)(q_i n + r_i, q_j n + r_j) = (M_{r_i, r_j}).coeff (q_j - q_i)`. -/
def toPeriodic (hn : 0 < n) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : ℤ → ℤ → F :=
  fun i j =>
    let ri : Fin n := ⟨(i % (n : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      have h1 : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i (ne_of_gt hpos)
      have h2 : i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i hpos
      omega⟩
    let rj : Fin n := ⟨(j % (n : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      have h1 : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (ne_of_gt hpos)
      have h2 : j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos j hpos
      omega⟩
    (M ri rj).coeff (j / (n : ℤ) - i / (n : ℤ))

/-- Explicit `SL_2(F[t, t⁻¹])_{≤ 1}` witness admitting Gaussian decomposition:
`[[1, t⁻¹], [t, 2]]`. -/
def witnessGood : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) :=
  !![1, T (-1); T 1, C 2]

/-- Explicit `SL_2(F[t, t⁻¹])_{≤ 1}` witness failing Birkhoff factorization:
`[[t, 0], [0, t⁻¹]]`. -/
def witnessBirkhoffFail : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) :=
  !![T 1, 0; 0, T (-1)]

/-- Explicit `SL_2(F[t, t⁻¹])_{≤ 0}` witness inside the Birkhoff cell `G^- · G^+`
yet outside the Gaussian decomposition cell `U^- · B^min`: `[[0, -1], [1, 0]]`. -/
def witnessGaussianFail : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) :=
  !![0, -1; 1, 0]

end Definitions

/-- Complete algebraic characterization of Gaussian decomposition in the polynomial loop group
`SL_n(F[t, t⁻¹])` (MathOverflow 268765). -/
theorem main :
    -- Part 1: Subgroup closure of U^- and B^min, trivial intersection, and uniqueness of decomposition
    (∀ (F : Type) [Field F] (n : ℕ),
      (∀ u₁ u₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inUMinus u₁ → inUMinus u₂ → inUMinus (u₁ * u₂) ∧ inUMinus u₁.adjugate) ∧
      (∀ b₁ b₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inBMin b₁ → inBMin b₂ → inBMin (b₁ * b₂) ∧ inBMin b₁.adjugate) ∧
      (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inUMinus M → inBMin M → M = 1) ∧
      (∀ u₁ u₂ b₁ b₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inUMinus u₁ → inUMinus u₂ → inBMin b₁ → inBMin b₂ →
        u₁ * b₁ = u₂ * b₂ → u₁ = u₂ ∧ b₁ = b₂)) ∧
    -- Part 2: Ind-variety filtration compatibility under multiplication, inversion, and exhaustiveness
    (∀ (F : Type) [Field F] (n : ℕ),
      (∀ d₁ d₂ : ℕ, ∀ M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inFiltration d₁ M → inFiltration d₂ N → inFiltration (d₁ + d₂) (M * N)) ∧
      (∀ d : ℕ, ∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inFiltration d M → inFiltration ((n - 1) * d) M.adjugate) ∧
      (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        M.det = 1 → ∃ d : ℕ, inFiltration d M)) ∧
    -- Part 3: Exact Birkhoff Toeplitz criterion (M ∈ G^- · G^+ ↔ T_+(M) is bijective)
    (∀ (F : Type) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)),
      M.det = 1 →
      ((∃ gNeg gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
          inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos) ↔
        Function.Bijective (toeplitzPos M))) ∧
    -- Part 4: Two-stage Birkhoff + leading principal minor criterion for U^- · B^min
    (∀ (F : Type) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)),
      M.det = 1 →
      ((∃ u b : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
          inUMinus u ∧ inBMin b ∧ M = u * b) ↔
        (∃ gNeg gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
          inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos ∧
          ∀ k : Fin n, (leadingSubmatrix (evalZero gPos) k).det ≠ 0))) ∧
    -- Part 5: Exact affine fundamental-weight half-line projection criterion
    (∀ (F : Type) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)),
      M.det = 1 →
      ((∃ u b : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
          inUMinus u ∧ inBMin b ∧ M = u * b) ↔
        (∀ k : ℕ, k ≤ n → Function.Bijective (toeplitzW k M)))) ∧
    -- Part 6: Faithful n-periodic ℤ × ℤ matrix embedding & triangular characterization
    (∀ (F : Type) [Field F] (n : ℕ) (hn : 0 < n),
      (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F), ∀ i j : ℤ,
        toPeriodic hn M (i + n) (j + n) = toPeriodic hn M i j) ∧
      (∀ M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        toPeriodic hn M = toPeriodic hn N → M = N) ∧
      (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inBMin M ↔ (M.det = 1 ∧ ∀ i j : ℤ, j < i → toPeriodic hn M i j = 0)) ∧
      (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
        inUMinus M ↔ (M.det = 1 ∧ (∀ i j : ℤ, i < j → toPeriodic hn M i j = 0) ∧
          ∀ i : ℤ, toPeriodic hn M i i = 1))) ∧
    -- Part 7: Explicit SL_2(F[t, t⁻¹]) witnesses separating the three strata
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      (inFiltration 1 (witnessGood (F := F)) ∧
        ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
          inUMinus u ∧ inBMin b ∧ witnessGood = u * b) ∧
      (inFiltration 1 (witnessBirkhoffFail (F := F)) ∧
        ¬ ∃ gNeg gPos : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
          inGMinus gNeg ∧ inGPlus gPos ∧ witnessBirkhoffFail = gNeg * gPos) ∧
      (inFiltration 0 (witnessGaussianFail (F := F)) ∧
        (∃ gNeg gPos : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
          inGMinus gNeg ∧ inGPlus gPos ∧ witnessGaussianFail = gNeg * gPos) ∧
        ¬ ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
          inUMinus u ∧ inBMin b ∧ witnessGaussianFail = u * b)) := by
  sorry

end OMA.S_mo_268765
