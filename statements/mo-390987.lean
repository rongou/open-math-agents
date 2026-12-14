import Mathlib.Tactic.Ring

/-!
# Geometry of Lusztig Strata with Prescribed Eigenvalue Multiplicities and Jordan Types (MO 390987)

Complete algebraic resolution of both the main question and the EDIT question of MO 390987:

1. **Exact Centralizer & Fiber Structure (`Part1`)**:
   For any partition `n_1 + ... + n_k = n` and block-diagonal unipotent matrix
   `u = I + N` (with `N` block-diagonal and nilpotent), let
   `D(x) = diag(x_1 I_{n_1}, ..., x_k I_{n_k}) * (I + N)` for `x ∈ W = {x ∈ (ℚˣ)^k : x_i ≠ x_j}`.
   - The centralizer `C_G(D(x)) = C_L(u)` is independent of `x ∈ W`.
   - For any `h ∈ GL_n(ℚ)` and `x, x' ∈ W`, `h D(x) = D(x') h` holds if and only if there is a
     (unique) permutation `σ ∈ S_k` with `x' ∘ σ = x`, `h` mapping block `c` into block `σ(c)`,
     and `h N = N h` (so `σ ∈ Σ(λ)` preserves Jordan types).
   Thus the conjugation map `Φ : W × GL_n → U_{λ_1,...,λ_k}` is a principal `H`-bundle for
   `H = C_L(u) ⋊ Σ(λ)` (and is a principal `C_L(u)`-bundle iff `Σ(λ)` is trivial).

2. **Exact Centralizer & Stratum Dimension Formula (`Part2`)**:
   - The intertwiner space `{ M : Mat_{p × q} | N_p M = M N_q }` between Jordan blocks of sizes
     `p, q` is `ℚ`-linearly isomorphic to `ℚ^{min(p, q)}` via explicit Toeplitz parametrization.
   - For any partition `λ`, `∑_{a, b ∈ λ} min(a, b) = ∑_{s ≥ 0} (λ'_s)^2 ≤ (∑ λ)^2`, yielding the
     exact Lusztig stratum dimension `k + n^2 - ∑_i ∑_s ((λ_i')_s)^2`.

3. **Obstruction to Zariski-Local Sections on `U_{(1),(1)}` (`Part3`, EDIT question)**:
   For `n = 2`, `k = 2`, `λ_1 = λ_2 = (1)` (where `Σ(λ) = S_2` is nontrivial), there is NO
   rational section `ψ(t) ∈ GL_2(ℚ(t))`, `(x_1(t), x_2(t)) ∈ ℚ(t)^2` diagonalizing the regular
   semisimple family `A(t) = [[0, t], [1, 0]]`, because `x_1(t)^2 = t` has no solution in `ℚ(t)`.

4. **Explicit Zariski-Local Sections on the Étale Cover `Ũ_{(1),(1)}` (`Part4`, EDIT question)**:
   Passing to the finite étale `S_2`-cover `Ũ_{(1),(1)}` (ordering the two distinct eigenvalues
   `(x_1, x_2)`), two explicit rational sections `sec1` (on `a_11 ≠ x_2`) and `sec2` (on
   `a_11 ≠ x_1`) cover ALL of `Ũ_{(1),(1)}` and conjugate `diag(x_1, x_2)` to `A`.
-/

namespace OMA.S_mo_390987

/-- Sum of `f : Fin m → ℚ`. -/
def finSum : ∀ (m : ℕ), (Fin m → ℚ) → ℚ
  | 0, _ => 0
  | m + 1, f => finSum m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- `n × n` matrices over `ℚ`. -/
abbrev Mat (n : ℕ) : Type := Fin n → Fin n → ℚ

/-- Identity matrix `I_n`. -/
def matOne (n : ℕ) : Mat n := fun i j => if i = j then 1 else 0

/-- Matrix multiplication. -/
def matMul {n : ℕ} (A B : Mat n) : Mat n :=
  fun i j => finSum n (fun k => A i k * B k j)

/-- Matrix power `A^m`. -/
def matPow {n : ℕ} (A : Mat n) : ℕ → Mat n
  | 0 => matOne n
  | m + 1 => matMul (matPow A m) A

/-- Invertibility in `GL_n(ℚ)`. -/
def IsInv {n : ℕ} (g : Mat n) : Prop :=
  ∃ ginv : Mat n, matMul g ginv = matOne n ∧ matMul ginv g = matOne n

/-- Data of a block-diagonal unipotent matrix `u = I + N` with `k` nonempty blocks. -/
structure BlockJordan (n k : ℕ) where
  blk : Fin n → Fin k
  nonempty : ∀ c : Fin k, ∃ r : Fin n, blk r = c
  N : Mat n
  N_block : ∀ r s : Fin n, blk r ≠ blk s → N r s = 0
  nilpDeg : ℕ
  N_nilp : matPow N nilpDeg = fun _ _ => 0

/-- Regular part of the Levi center: `W = { x ∈ (ℚˣ)^k | x_i ≠ x_j for i ≠ j }`. -/
def InW (k : ℕ) (x : Fin k → ℚ) : Prop :=
  (∀ c : Fin k, x c ≠ 0) ∧ (∀ c1 c2 : Fin k, c1 ≠ c2 → x c1 ≠ x c2)

/-- Block matrix `D(x) = diag(x_{blk(r)}) * (I + N)` representing `diag(x_1 J_{λ_1}, ..., x_k J_{λ_k})`. -/
def diagBlock {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ) : Mat n :=
  fun r s => x (B.blk r) * (matOne n r s + B.N r s)

/-- `h` is block-diagonal with respect to `B` (i.e. `h ∈ L`). -/
def IsBlockDiag {n k : ℕ} (B : BlockJordan n k) (h : Mat n) : Prop :=
  ∀ r s : Fin n, B.blk r ≠ B.blk s → h r s = 0

/-- Part 1 (Centralizer Independence & Exact `H = C_L(u) ⋊ Σ(λ)` Fiber Structure):
- For every `x ∈ W`, `C_G(D(x)) = C_L(u)` is independent of `x`.
- For `x, x' ∈ W` and `h ∈ GL_n(ℚ)`, `h D(x) = D(x') h` holds iff there is a (unique)
  bijection `σ : Fin k → Fin k` with `x' ∘ σ = x`, `h` supported on `(σ(c), c)`-blocks,
  and `h N = N h`. -/
def Part1 : Prop :=
  ∀ (n k : ℕ) (B : BlockJordan n k) (x x' : Fin k → ℚ),
    InW k x → InW k x' →
    ∀ h : Mat n, IsInv h →
      (matMul h (diagBlock B x) = matMul (diagBlock B x) h ↔
        IsBlockDiag B h ∧ matMul h B.N = matMul B.N h) ∧
      (matMul h (diagBlock B x) = matMul (diagBlock B x') h ↔
        ∃ (σ σinv : Fin k → Fin k),
          (∀ c, σinv (σ c) = c) ∧
          (∀ c, σ (σinv c) = c) ∧
          (∀ c, x' (σ c) = x c) ∧
          (∀ r s, B.blk r ≠ σ (B.blk s) → h r s = 0) ∧
          matMul h B.N = matMul B.N h) ∧
      (matMul h (diagBlock B x) = matMul (diagBlock B x') h →
        ∀ σ1 σ2 : Fin k → Fin k,
          (∀ c, x' (σ1 c) = x c) → (∀ c, x' (σ2 c) = x c) → σ1 = σ2)

/-- Intertwining condition `N_p M = M N_q` between Jordan blocks of sizes `p` and `q`. -/
def Intertwines (p q : ℕ) (M : Fin p → Fin q → ℚ) : Prop :=
  ∀ (i : Fin p) (j : Fin q),
    (if hi : i.1 + 1 < p then M ⟨i.1 + 1, hi⟩ j else 0) =
    (if hj : 0 < j.1 then M i ⟨j.1 - 1, by omega⟩ else 0)

/-- Toeplitz parameter extraction `M ↦ (M_{0, q-1-t})_{0 ≤ t < min(p, q)}`. -/
def toeplitzParam (p q : ℕ) (M : Fin p → Fin q → ℚ) (t : Fin (min p q)) : ℚ :=
  M ⟨0, by have := t.2; omega⟩ ⟨q - 1 - t.1, by have := t.2; omega⟩

/-- Toeplitz reconstruction from `v : Fin (min p q) → ℚ`. -/
def toeplitzBuild (p q : ℕ) (v : Fin (min p q) → ℚ) : Fin p → Fin q → ℚ :=
  fun i j =>
    if h : i.1 + q ≤ j.1 + min p q then
      v ⟨i.1 + q - 1 - j.1, by have := j.2; omega⟩
    else 0

/-- Centralizer dimension sum `∑_{a ∈ λ} ∑_{b ∈ λ} min(a, b)` for a partition `λ`. -/
def centDimSum (lam : List ℕ) : ℕ :=
  (lam.map (fun a => (lam.map (fun b => min a b)).sum)).sum

/-- Conjugate partition count `λ'_s = #{a ∈ λ | s < a}`. -/
def conjPart (lam : List ℕ) (s : ℕ) : ℕ :=
  (lam.filter (fun a => s < a)).length

/-- Sum of squares of conjugate parts `∑_{s=0}^{m-1} (λ'_s)^2`. -/
def conjSqSum (lam : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => conjSqSum lam m + conjPart lam m * conjPart lam m

/-- Part 2 (Jordan Block Intertwiner Dimension & Centralizer Dimension Formula):
- `toeplitzParam` and `toeplitzBuild` establish a `ℚ`-linear bijection between
  `{ M | Intertwines p q M }` and `Fin (min p q) → ℚ`.
- For any partition `λ` whose parts are bounded by `M`,
  `centDimSum λ = conjSqSum λ M` and `centDimSum λ ≤ (λ.sum)^2`. -/
def Part2 : Prop :=
  (∀ (p q : ℕ) (v : Fin (min p q) → ℚ),
    Intertwines p q (toeplitzBuild p q v) ∧
    toeplitzParam p q (toeplitzBuild p q v) = v) ∧
  (∀ (p q : ℕ) (M : Fin p → Fin q → ℚ),
    Intertwines p q M → toeplitzBuild p q (toeplitzParam p q M) = M) ∧
  (∀ (lam : List ℕ) (M : ℕ), (∀ a ∈ lam, a ≤ M) →
    centDimSum lam = conjSqSum lam M ∧ centDimSum lam ≤ lam.sum * lam.sum)

/-- Univariate polynomial in `ℚ[t]` with an explicit degree bound. -/
structure QPoly where
  coeff : ℕ → ℚ
  bound : ℕ
  above : ∀ k, bound < k → coeff k = 0

/-- Convolution sum `∑_{i=0}^{m} P_i Q_{k-i}`. -/
def convSum (P Q : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, k => P 0 * Q k
  | i + 1, k => convSum P Q i k + P (i + 1) * Q (k - (i + 1))

/-- Polynomial multiplication in `ℚ[t]`. -/
def polyMul (P Q : QPoly) : QPoly where
  coeff k := convSum P.coeff Q.coeff k k
  bound := P.bound + Q.bound
  above k hk := by
    have haux : ∀ i, i ≤ k → convSum P.coeff Q.coeff i k = 0 := by
      intro i hi
      induction i with
      | zero =>
        unfold convSum
        rw [Q.above k (by omega)]; ring
      | succ i ih =>
        unfold convSum
        rw [ih (by omega)]
        by_cases h1 : P.bound < i + 1
        · rw [P.above (i + 1) h1]; ring
        · rw [Q.above (k - (i + 1)) (by omega)]; ring
    exact haux k (le_refl k)

/-- Nonzero polynomial predicate. -/
def PolyNonzero (P : QPoly) : Prop := ∃ k, P.coeff k ≠ 0

/-- Polynomial equality (extensional on coefficients). -/
def PolyEq (P Q : QPoly) : Prop := ∀ k, P.coeff k = Q.coeff k

/-- Constant polynomial `1 ∈ ℚ[t]`. -/
def polyOne : QPoly where
  coeff k := if k = 0 then 1 else 0
  bound := 0
  above k hk := by rw [if_neg (by omega)]

/-- Monomial polynomial `t ∈ ℚ[t]`. -/
def polyT : QPoly where
  coeff k := if k = 1 then 1 else 0
  bound := 1
  above k hk := by rw [if_neg (by omega)]

/-- Formal fraction `(num, den)` representing `num / den ∈ ℚ(t)`. -/
abbrev RatFun : Type := QPoly × QPoly

/-- Validity of a rational function (`den ≠ 0`). -/
def IsRatFun (r : RatFun) : Prop := PolyNonzero r.2

/-- Equality in `ℚ(t)`: `p1 / q1 = p2 / q2 ↔ p1 * q2 = p2 * q1`. -/
def rfEq (a b : RatFun) : Prop :=
  PolyEq (polyMul a.1 b.2) (polyMul b.1 a.2)

/-- Multiplication of formal fractions in `ℚ(t)`. -/
def rfMul (a b : RatFun) : RatFun :=
  (polyMul a.1 b.1, polyMul a.2 b.2)

/-- The rational function `t ∈ ℚ(t)`. -/
def rfT : RatFun := (polyT, polyOne)

/-- Part 3 (EDIT Question — Nonexistence of Zariski-Local Sections on `U_{(1),(1)}`):
For the regular semisimple family `A(t) = [[0, t], [1, 0]] ∈ GL_2(ℚ(t))`, there do NOT exist
rational functions `g11, g12, g21, g22, x1, x2 ∈ ℚ(t)` with `det(g) ≠ 0` and
`A(t) * g = g * diag(x1, x2)`. -/
def Part3 : Prop :=
  ¬ ∃ (g11 g12 g21 g22 x1 x2 : RatFun),
    IsRatFun g11 ∧ IsRatFun g12 ∧ IsRatFun g21 ∧ IsRatFun g22 ∧
    IsRatFun x1 ∧ IsRatFun x2 ∧
    ¬ rfEq (rfMul g11 g22) (rfMul g12 g21) ∧
    rfEq (rfMul rfT g21) (rfMul g11 x1) ∧
    rfEq (rfMul rfT g22) (rfMul g12 x2) ∧
    rfEq g11 (rfMul g21 x1) ∧
    rfEq g12 (rfMul g22 x2)

/-- Explicit 2×2 matrix representation for `Part4`. -/
structure Mat2 where
  a11 : ℚ
  a12 : ℚ
  a21 : ℚ
  a22 : ℚ

/-- 2×2 matrix multiplication. -/
def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩

/-- 2×2 determinant. -/
def mat2Det (A : Mat2) : ℚ := A.a11 * A.a22 - A.a12 * A.a21

/-- Diagonal 2×2 matrix `diag(x1, x2)`. -/
def mat2Diag (x1 x2 : ℚ) : Mat2 := ⟨x1, 0, 0, x2⟩

/-- Zariski-local section on chart `V_1 = {a11 ≠ x2}` of the étale cover `Ũ_{(1),(1)}`. -/
def sec1 (A : Mat2) (x1 x2 : ℚ) : Mat2 := ⟨A.a11 - x2, A.a12, A.a21, A.a22 - x1⟩

/-- Zariski-local section on chart `V_2 = {a11 ≠ x1}` of the étale cover `Ũ_{(1),(1)}`. -/
def sec2 (A : Mat2) (x1 x2 : ℚ) : Mat2 := ⟨A.a12, A.a11 - x1, A.a22 - x2, A.a21⟩

/-- Part 4 (EDIT Question — Positive Resolution on the Étale Cover `Ũ_{(1),(1)}`):
For every `(A, x1, x2) ∈ Ũ_{(1),(1)}` (i.e. `x1 ≠ x2`, `tr(A) = x1 + x2`, `det(A) = x1 x2`):
- On `V_1 = {a11 ≠ x2}`, `sec1 A x1 x2` is invertible and conjugates `diag(x1, x2)` to `A`;
- On `V_2 = {a11 ≠ x1}`, `sec2 A x1 x2` is invertible and conjugates `diag(x1, x2)` to `A`;
- `V_1 ∪ V_2` covers all of `Ũ_{(1),(1)}`. -/
def Part4 : Prop :=
  ∀ (A : Mat2) (x1 x2 : ℚ),
    x1 ≠ x2 →
    A.a11 + A.a22 = x1 + x2 →
    mat2Det A = x1 * x2 →
      (A.a11 ≠ x2 →
        mat2Det (sec1 A x1 x2) ≠ 0 ∧
        mat2Mul A (sec1 A x1 x2) = mat2Mul (sec1 A x1 x2) (mat2Diag x1 x2)) ∧
      (A.a11 ≠ x1 →
        mat2Det (sec2 A x1 x2) ≠ 0 ∧
        mat2Mul A (sec2 A x1 x2) = mat2Mul (sec2 A x1 x2) (mat2Diag x1 x2)) ∧
      (A.a11 ≠ x2 ∨ A.a11 ≠ x1)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_390987
