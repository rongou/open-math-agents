import Mathlib.Tactic.Ring

namespace OMA.S_mo_470476

/-!
# Inverse direction of Hodge index theorem (mo-470476)

Reference: https://mathoverflow.net/questions/470476

We formalize the inverse Hodge index problem for symmetric integer intersection matrices
of signature `(1, n - 1)` and resolve the concrete 4x4 target matrix `M₀`:
- `M₀` is symmetric, even, has determinant `-12` (hence is not unimodular and cannot be
  the full cohomology lattice `H²(X, ℤ)/tors` of a smooth compact surface), and satisfies
  the Hodge index signature `(1, 3)` both via rational diagonalization and via negative
  definiteness on the orthogonal complement of a positive class.
- `M₀` admits explicit primitive isometric embeddings into the Picard intersection lattices
  of `Bl₆(ℙ¹ × ℙ¹)` and `Bl₇(ℙ²)` with all four basis images satisfying the smooth rational
  curve adjunction equation `D² + D · K = -2`.
- `M₀` admits an explicit primitive isometric embedding into the even unimodular K3 lattice
  `Λ_K3 = U⊕³ ⊕ E₈(-1)⊕²` (realizing `M₀` as the full Néron-Severi lattice of a smooth
  projective K3 surface by surjectivity of the K3 period map).
- For every `n ≥ 1`, the standard blow-up lattice `Pic(Bl_{n-1}(ℙ²)) = I_{1, n-1}` is
  symmetric, unimodular, and has Hodge signature `(1, n - 1)`.
-/

/-- Finite sum over `Fin n` in `ℤ`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Identity matrix of size `n × n` over `ℤ`. -/
def matId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication of `n × n` integer matrices. -/
def matMul (n : Nat) (A B : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => finSum n (fun k => A i k * B k j)

/-- Matrix transpose of an `n × n` integer matrix. -/
def matTranspose (n : Nat) (A : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => A j i

/-- Diagonal integer matrix with entries `d`. -/
def matDiag (n : Nat) (d : Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => if i = j then d i else 0

/-- Scalar multiple of an `n × n` integer matrix. -/
def matScale (n : Nat) (c : Int) (A : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => c * A i j

/-- Symmetry of an `n × n` integer matrix. -/
def IsSymmetric (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, M i j = M j i

/-- Bilinear form `uᵀ M v` associated to an `n × n` integer matrix `M`. -/
def bilinForm (n : Nat) (M : Fin n → Fin n → Int) (u v : Fin n → Int) : Int :=
  finSum n (fun i => u i * finSum n (fun j => M i j * v j))

/-- Quadratic form `vᵀ M v` associated to an `n × n` integer matrix `M`. -/
def quadForm (n : Nat) (M : Fin n → Fin n → Int) (v : Fin n → Int) : Int :=
  bilinForm n M v v

/-- An integer lattice `(ℤⁿ, M)` is even if `vᵀ M v` is even for all `v ∈ ℤⁿ`. -/
def IsEvenLattice (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  ∀ v : Fin n → Int, 2 ∣ quadForm n M v

/-- An `n × n` integer matrix is unimodular if it has an integer two-sided inverse. -/
def IsUnimodular (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  ∃ N : Fin n → Fin n → Int, matMul n M N = matId n ∧ matMul n N M = matId n

/--
An `n × n` symmetric integer matrix `M` has Hodge signature `(1, n - 1)` if there exists
a rationally invertible integer matrix `P` (witnessed by `Q` and `c ≠ 0` with `P Q = Q P = c I`)
such that `Pᵀ M P = diag(d)` with `d 0 > 0` and `d i < 0` for all `i.val > 0`.
-/
def HasHodgeSignature (n : Nat) (M : Fin n → Fin n → Int) : Prop :=
  ∃ (P Q : Fin n → Fin n → Int) (c : Int) (d : Fin n → Int),
    c ≠ 0 ∧
    matMul n P Q = matScale n c (matId n) ∧
    matMul n Q P = matScale n c (matId n) ∧
    matMul n (matMul n (matTranspose n P) M) P = matDiag n d ∧
    (∀ i : Fin n, if i.val = 0 then 0 < d i else d i < 0)

/-- Determinant of a 3×3 integer matrix. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- Exact determinant of a 4×4 integer matrix via cofactor expansion along row 0. -/
def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

/--
A linear map `ϕ : ℤⁿ → ℤᵐ` (represented by its `n` basis images `cols : Fin n → Fin m → Int`)
is a primitive isometric embedding from `(ℤⁿ, M)` into `(ℤᵐ, L)` if:
1. It preserves the bilinear pairing on all basis vectors (hence on all of `ℤⁿ`);
2. Its cokernel is torsion-free: whenever `k ≠ 0` divides every coordinate of `∑ i, v i • cols i`,
   `k` divides every coordinate of `v`.
-/
def IsPrimitiveIsometricEmbedding (n m : Nat)
    (M : Fin n → Fin n → Int) (L : Fin m → Fin m → Int)
    (cols : Fin n → Fin m → Int) : Prop :=
  (∀ i j : Fin n, bilinForm m L (cols i) (cols j) = M i j) ∧
  (∀ (k : Int) (v : Fin n → Int), k ≠ 0 →
    (∀ r : Fin m, k ∣ finSum n (fun i => v i * cols i r)) →
    ∀ i : Fin n, k ∣ v i)

/-- The concrete 4×4 target intersection matrix `M₀` from mo-470476. -/
def targetMat : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩, ⟨3, _⟩ => 0

/--
Intersection matrix of `Pic(Bl_r(ℙ²)) ≅ I_{1, r}` on basis `(H, E₁, ..., E_r)`:
`H² = 1`, `E_i² = -1`, all cross-intersections `0`.
-/
def blP2Mat (r : Nat) : Fin (r + 1) → Fin (r + 1) → Int :=
  fun i j => if i = j then (if i.val = 0 then 1 else -1) else 0

/-- Canonical class `K = -3 H + ∑ E_i` on `Bl_r(ℙ²)`. -/
def blP2Canonical (r : Nat) : Fin (r + 1) → Int :=
  fun i => if i.val = 0 then -3 else 1

/-- Hyperplane class `H` on `Bl_r(ℙ²)`. -/
def blP2Hyperplane (r : Nat) : Fin (r + 1) → Int :=
  fun i => if i.val = 0 then 1 else 0

/--
Intersection matrix of `Pic(Bl_r(ℙ¹ × ℙ¹))` on basis `(F₁, F₂, E₁, ..., E_r)`:
`F₁² = F₂² = 0`, `F₁ · F₂ = 1`, `E_i² = -1`, all other pairings `0`.
-/
def blQuadMat (r : Nat) : Fin (r + 2) → Fin (r + 2) → Int :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
    else if i = j ∧ 2 ≤ i.val then -1
    else 0

/-- Canonical class `K = -2 F₁ - 2 F₂ + ∑ E_i` on `Bl_r(ℙ¹ × ℙ¹)`. -/
def blQuadCanonical (r : Nat) : Fin (r + 2) → Int :=
  fun i => if i.val < 2 then -2 else 1

/-- First ruling class `F₁` on `Bl_r(ℙ¹ × ℙ¹)`. -/
def blQuadRuling1 (r : Nat) : Fin (r + 2) → Int :=
  fun i => if i.val = 0 then 1 else 0

/-- Second ruling class `F₂` on `Bl_r(ℙ¹ × ℙ¹)`. -/
def blQuadRuling2 (r : Nat) : Fin (r + 2) → Int :=
  fun i => if i.val = 1 then 1 else 0

/-- Negative `E₈` Cartan matrix `E₈(-1)` of size `8 × 8`. -/
def negE8Mat : Fin 8 → Fin 8 → Int :=
  fun i j =>
    if i = j then -2
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
    else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 1
    else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 1
    else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then 1
    else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1
    else if (i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5) then 1
    else if (i.val = 2 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 2) then 1
    else 0

/--
The K3 intersection lattice `Λ_K3 = U⊕³ ⊕ E₈(-1)⊕²` of rank 22:
- coordinates `0..5` form three hyperbolic planes `U` (`(0,1)`, `(2,3)`, `(4,5)`);
- coordinates `6..13` form the first copy of `E₈(-1)`;
- coordinates `14..21` form the second copy of `E₈(-1)`.
-/
def k3LatticeMat : Fin 22 → Fin 22 → Int :=
  fun i j =>
    if i.val < 6 ∧ j.val < 6 then
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
         (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
         (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1
      else 0
    else if h1 : 6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14 then
      negE8Mat ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
    else if h2 : 14 ≤ i.val ∧ 14 ≤ j.val then
      negE8Mat ⟨i.val - 14, by omega⟩ ⟨j.val - 14, by omega⟩
    else 0

/--
Inverse Hodge index theorem for `M₀` and general signature-`(1, n - 1)` lattices:
1. `M₀` is symmetric, even, has `det(M₀) = -12` (hence is not unimodular), and has Hodge
   signature `(1, 3)` — with `e₊ = (1,1,1,1)` satisfying `e₊ᵀ M₀ e₊ > 0` and `vᵀ M₀ v < 0`
   for every nonzero `v ∈ ℤ⁴` orthogonal to `e₊`.
2. `M₀` embeds primitively and isometrically into `Pic(Bl₆(ℙ¹ × ℙ¹))` with all four basis
   images satisfying smooth rational curve adjunction `D² + D · K = -2` and `D · F₁, D · F₂ ≥ 0`.
3. `M₀` embeds primitively and isometrically into `Pic(Bl₇(ℙ²))` with all four basis images
   satisfying `C² + C · K = -2` and positive degree `C · H > 0`.
4. The K3 lattice `Λ_K3 = U⊕³ ⊕ E₈(-1)⊕²` is symmetric, even, and unimodular, and `M₀`
   embeds primitively and isometrically into `Λ_K3`.
5. General inverse Hodge index facts: every `4 × 4` unimodular integer matrix has `det = ±1`
   (obstructing non-unimodular lattices such as `M₀` from being `H²(X, ℤ)/tors`), whereas
   for every `r : Nat`, `Pic(Bl_r(ℙ²)) = I_{1, r}` is symmetric, unimodular, and has Hodge
   signature `(1, r)`.
-/
theorem main :
    (IsSymmetric 4 targetMat ∧
      IsEvenLattice 4 targetMat ∧
      det4 targetMat = -12 ∧
      ¬ IsUnimodular 4 targetMat ∧
      HasHodgeSignature 4 targetMat ∧
      (let e : Fin 4 → Int := fun _ => 1
       0 < quadForm 4 targetMat e ∧
       ∀ v : Fin 4 → Int, bilinForm 4 targetMat e v = 0 →
         (∃ i : Fin 4, v i ≠ 0) → quadForm 4 targetMat v < 0)) ∧
    (∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blQuadMat 6) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blQuadMat 6) (cols i) +
          bilinForm 8 (blQuadMat 6) (cols i) (blQuadCanonical 6) = -2 ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling1 6) ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (cols i) (blQuadRuling2 6)) ∧
    (∃ cols : Fin 4 → Fin 8 → Int,
      IsPrimitiveIsometricEmbedding 4 8 targetMat (blP2Mat 7) cols ∧
      ∀ i : Fin 4,
        quadForm 8 (blP2Mat 7) (cols i) +
          bilinForm 8 (blP2Mat 7) (cols i) (blP2Canonical 7) = -2 ∧
        0 < bilinForm 8 (blP2Mat 7) (cols i) (blP2Hyperplane 7)) ∧
    (IsSymmetric 22 k3LatticeMat ∧
      IsEvenLattice 22 k3LatticeMat ∧
      IsUnimodular 22 k3LatticeMat ∧
      ∃ cols : Fin 4 → Fin 22 → Int,
        IsPrimitiveIsometricEmbedding 4 22 targetMat k3LatticeMat cols) ∧
    ((∀ M : Fin 4 → Fin 4 → Int, IsUnimodular 4 M → det4 M = 1 ∨ det4 M = -1) ∧
      ∀ r : Nat,
        IsSymmetric (r + 1) (blP2Mat r) ∧
        IsUnimodular (r + 1) (blP2Mat r) ∧
        HasHodgeSignature (r + 1) (blP2Mat r)) := by
  sorry

end OMA.S_mo_470476
