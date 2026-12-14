import Mathlib.Analysis.Real.Sqrt

namespace OMA.S_mo_159949

/-!
# States and Extremal States of Quantum SU(2) and the Podleś Sphere (`mo-159949`)

For `0 < q < 1`, we formalize the concrete `*`-representation theory, generator-level state
spaces, complete classification and extremality of pure states, and Haar-state decomposition
for Woronowicz's quantum group `SU_q(2)` and the standard Podleś sphere `S²_q`:

1. **Part 1 (Quantum `SU_q(2)` Irreducible `*`-Representations)**:
   Complete classification of 1D `*`-representations (`χ_u` with `|u| = 1`, `γ = 0`), explicit
   construction of the infinite-dimensional `*`-representations `π_u` on `ℓ²_fin(ℕ)` (`|u| = 1`),
   Schur's Lemma (irreducibility of every `π_u`), and pairwise inequivalence (`u ≠ v` forces
   every intertwiner to vanish on all basis vectors).
2. **Part 2 (Standard Podleś Sphere `S²_q` Embedding & Uniqueness)**:
   Universal embedding `(A, B, B*) = (γ*γ, αγ*, γα*)` from any `SU_q(2)` `*`-representation,
   complete classification of 1D `*`-representations of `S²_q` (uniqueness of the counit `ε`),
   unitary equivalence of all restrictions `π_u|_{S²_q}` with the single irreducible
   representation `π_{S²_q}`, and Schur's Lemma for `π_{S²_q}`.
3. **Part 3 (Generator-Level Vector States, Moment Bounds & Projective Uniqueness)**:
   Normalization, positivity, explicit generator moments `ω_v(A^k) = ∑ |v_n|² q^{2kn}`, sharp
   Cauchy–Schwarz generator inequalities `0 ≤ ω_v(A) ≤ 1`, `ω_v(A^{k+1}) ≤ ω_v(A^k)`,
   `|ω_v(B)|² ≤ ω_v(A) - ω_v(A²)`, and projective uniqueness of vector states up to unit phase.
4. **Part 4 (Extremality / Pure State Theorem)**:
   Every `*`-character (including `χ_u` on `SU_q(2)` and `ε` on `S²_q`) is an extremal state;
   every unit vector state `ω_v` on the finite-rank matrix `*`-algebra `M_N(ℂ)` (compressing
   `π_{S²_q}` / `π_u`) is an extremal state; any nontrivial convex combination of distinct
   states is non-extremal.
5. **Part 5 (Exact Haar State Decomposition & Non-Extremality)**:
   Exact Jackson `q`-integral moment identity for `h(A^k) = (1 - q²) / (1 - q^{2(k+1)})` as
   the convex combination `∑ (1 - q²) q^{2n} ω_{e_n}(A^k)` of extremal basis-vector states,
   and explicit convex splitting `h = (1 - q²) ω_{e_0} + q² h'` proving `h` is non-extremal.
-/

/-! ### Complex Arithmetic and Finite Sums (Zero Custom Structures) -/

/-- Complex zero `(0, 0)`. -/
def cZero : Real × Real := (0, 0)

/-- Complex one `(1, 0)`. -/
def cOne : Real × Real := (1, 0)

/-- Embed a real number into `ℂ = ℝ × ℝ`. -/
def cOfReal (r : Real) : Real × Real := (r, 0)

/-- Complex addition. -/
def cAdd (x y : Real × Real) : Real × Real := (x.1 + y.1, x.2 + y.2)

/-- Complex subtraction. -/
def cSub (x y : Real × Real) : Real × Real := (x.1 - y.1, x.2 - y.2)

/-- Complex multiplication. -/
def cMul (x y : Real × Real) : Real × Real :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Complex conjugation. -/
def cConj (x : Real × Real) : Real × Real := (x.1, -x.2)

/-- Squared complex modulus `|x|²`. -/
def cNormSq (x : Real × Real) : Real := x.1 * x.1 + x.2 * x.2

/-- Real scalar multiplication on `ℂ`. -/
def cSmul (r : Real) (x : Real × Real) : Real × Real := (r * x.1, r * x.2)

/-- Natural power in `ℂ`. -/
def cPow (z : Real × Real) : Nat → Real × Real
  | 0 => cOne
  | n + 1 => cMul (cPow z n) z

/-- Finite sum of `N` complex numbers `∑_{n=0}^{N-1} f n`. -/
def cSum : Nat → (Nat → Real × Real) → Real × Real
  | 0, _ => cZero
  | n + 1, f => cAdd (cSum n f) (f n)

/-- Finite sum of `N` real numbers `∑_{n=0}^{N-1} f n`. -/
def rSum : Nat → (Nat → Real) → Real
  | 0, _ => 0
  | n + 1, f => rSum n f + f n

/-! ### Finite-Support Hilbert Space `ℓ²_fin(ℕ)` and Linear Operators -/

/-- Support bound `ξ n = 0` for all `n ≥ N`. -/
def HasSupport (N : Nat) (ξ : Nat → Real × Real) : Prop :=
  ∀ n, N ≤ n → ξ n = cZero

/-- Sesquilinear inner product `⟨ξ, η⟩ = ∑_{n=0}^{N-1} conj(ξ n) * η n` (conjugate-linear in 1st arg). -/
def innerN (N : Nat) (ξ η : Nat → Real × Real) : Real × Real :=
  cSum N (fun n => cMul (cConj (ξ n)) (η n))

/-- Squared `ℓ²`-norm `‖ξ‖² = ∑_{n=0}^{N-1} |ξ n|²`. -/
def normSqN (N : Nat) (ξ : Nat → Real × Real) : Real :=
  rSum N (fun n => cNormSq (ξ n))

/-- Standard orthonormal basis vector `e_k`. -/
def basisE (k : Nat) : Nat → Real × Real :=
  fun n => if n = k then cOne else cZero

/-- Identity operator. -/
def opId : (Nat → Real × Real) → (Nat → Real × Real) := fun ξ => ξ

/-- Composition of operators `S ∘ T`. -/
def opComp (S T : (Nat → Real × Real) → (Nat → Real × Real)) :
    (Nat → Real × Real) → (Nat → Real × Real) :=
  fun ξ => S (T ξ)

/-- Sum of operators `S + T`. -/
def opAdd (S T : (Nat → Real × Real) → (Nat → Real × Real)) :
    (Nat → Real × Real) → (Nat → Real × Real) :=
  fun ξ n => cAdd (S ξ n) (T ξ n)

/-- Real scalar multiple of an operator `r • T`. -/
def opRSmul (r : Real) (T : (Nat → Real × Real) → (Nat → Real × Real)) :
    (Nat → Real × Real) → (Nat → Real × Real) :=
  fun ξ n => cSmul r (T ξ n)

/-- Operator power `T^k`. -/
def opPow (T : (Nat → Real × Real) → (Nat → Real × Real)) :
    Nat → (Nat → Real × Real) → (Nat → Real × Real)
  | 0 => opId
  | k + 1 => opComp (opPow T k) T

/-- `ℂ`-linearity of an operator on `Nat → ℂ`. -/
def IsLinearOp (T : (Nat → Real × Real) → (Nat → Real × Real)) : Prop :=
  (∀ ξ η n, T (fun k => cAdd (ξ k) (η k)) n = cAdd (T ξ n) (T η n)) ∧
  (∀ c ξ n, T (fun k => cMul c (ξ k)) n = cMul c (T ξ n))

/-- Exact Hilbert-space adjoint relation `⟨T ξ, η⟩ = ⟨ξ, T* η⟩` on finite-support vectors. -/
def IsAdjointPair (T Ts : (Nat → Real × Real) → (Nat → Real × Real)) : Prop :=
  ∀ N ξ η, HasSupport N ξ → HasSupport N η →
    ∃ M, N ≤ M ∧ HasSupport M (T ξ) ∧ HasSupport M (Ts η) ∧
      innerN M (T ξ) η = innerN M ξ (Ts η)

/-! ### Quantum `SU_q(2)` and Standard Podleś Sphere `S²_q` Representations -/

/-- A concrete `*`-representation of Woronowicz's quantum group `O(SU_q(2))`. -/
def IsSUq2Rep (q : Real)
    (α αs γ γs : (Nat → Real × Real) → (Nat → Real × Real)) : Prop :=
  IsLinearOp α ∧ IsLinearOp αs ∧ IsLinearOp γ ∧ IsLinearOp γs ∧
  IsAdjointPair α αs ∧ IsAdjointPair γ γs ∧
  (∀ ξ n, opAdd (opComp αs α) (opComp γs γ) ξ n = ξ n) ∧
  (∀ ξ n, opAdd (opComp α αs) (opRSmul (q * q) (opComp γs γ)) ξ n = ξ n) ∧
  (∀ ξ n, opComp γs γ ξ n = opComp γ γs ξ n) ∧
  (∀ ξ n, opComp α γ ξ n = opRSmul q (opComp γ α) ξ n) ∧
  (∀ ξ n, opComp α γs ξ n = opRSmul q (opComp γs α) ξ n)

/-- A 1-dimensional `*`-representation `(α, γ) ∈ ℂ²` of `O(SU_q(2))`. -/
def IsSUq2Char (q : Real) (α γ : Real × Real) : Prop :=
  cAdd (cMul (cConj α) α) (cMul (cConj γ) γ) = cOne ∧
  cAdd (cMul α (cConj α)) (cSmul (q * q) (cMul (cConj γ) γ)) = cOne ∧
  cMul (cConj γ) γ = cMul γ (cConj γ) ∧
  cMul α γ = cSmul q (cMul γ α) ∧
  cMul α (cConj γ) = cSmul q (cMul (cConj γ) α)

/-- Standard infinite-dimensional `SU_q(2)` generator `π_u(α)`. -/
noncomputable def suq2Alpha (q : Real) (ξ : Nat → Real × Real) (n : Nat) : Real × Real :=
  cSmul (Real.sqrt (1 - q ^ (2 * (n + 1)))) (ξ (n + 1))

/-- Standard infinite-dimensional `SU_q(2)` generator `π_u(α*)`. -/
noncomputable def suq2AlphaStar (q : Real) (ξ : Nat → Real × Real) : Nat → Real × Real
  | 0 => cZero
  | n + 1 => cSmul (Real.sqrt (1 - q ^ (2 * (n + 1)))) (ξ n)

/-- Standard infinite-dimensional `SU_q(2)` generator `π_u(γ)`. -/
def suq2Gamma (q : Real) (u : Real × Real) (ξ : Nat → Real × Real) (n : Nat) : Real × Real :=
  cMul u (cSmul (q ^ n) (ξ n))

/-- Standard infinite-dimensional `SU_q(2)` generator `π_u(γ*)`. -/
def suq2GammaStar (q : Real) (u : Real × Real) (ξ : Nat → Real × Real) (n : Nat) : Real × Real :=
  cMul (cConj u) (cSmul (q ^ n) (ξ n))

/-- A concrete `*`-representation of the standard Podleś sphere `O(S²_q)`. -/
def IsPodlesRep (q : Real)
    (A B Bs : (Nat → Real × Real) → (Nat → Real × Real)) : Prop :=
  IsLinearOp A ∧ IsLinearOp B ∧ IsLinearOp Bs ∧
  IsAdjointPair A A ∧ IsAdjointPair B Bs ∧
  (∀ ξ n, opComp B A ξ n = opRSmul (q * q) (opComp A B) ξ n) ∧
  (∀ ξ n, opComp Bs B ξ n = cSub (A ξ n) (opComp A A ξ n)) ∧
  (∀ ξ n, opComp B Bs ξ n =
    cSub (cSmul (q * q) (A ξ n)) (cSmul (q * q * q * q) (opComp A A ξ n)))

/-- A 1-dimensional `*`-representation `(A, B) ∈ ℂ²` of `O(S²_q)`. -/
def IsPodlesChar (q : Real) (A B : Real × Real) : Prop :=
  cConj A = A ∧
  cMul B A = cSmul (q * q) (cMul A B) ∧
  cMul (cConj B) B = cSub A (cMul A A) ∧
  cMul B (cConj B) = cSub (cSmul (q * q) A) (cSmul (q * q * q * q) (cMul A A))

/-- Podleś generator `A = γ* γ` embedded in `O(SU_q(2))`. -/
def podlesA (γ γs : (Nat → Real × Real) → (Nat → Real × Real)) :
    (Nat → Real × Real) → (Nat → Real × Real) :=
  opComp γs γ

/-- Podleś generator `B = α γ*` embedded in `O(SU_q(2))`. -/
def podlesB (α γs : (Nat → Real × Real) → (Nat → Real × Real)) :
    (Nat → Real × Real) → (Nat → Real × Real) :=
  opComp α γs

/-- Podleś generator `B* = γ α*` embedded in `O(SU_q(2))`. -/
def podlesBs (αs γ : (Nat → Real × Real) → (Nat → Real × Real)) :
    (Nat → Real × Real) → (Nat → Real × Real) :=
  opComp γ αs

/-- Unique infinite-dimensional irreducible representation `π_{S²_q}(A)`. -/
def podlesPiA (q : Real) : (Nat → Real × Real) → (Nat → Real × Real) :=
  podlesA (suq2Gamma q cOne) (suq2GammaStar q cOne)

/-- Unique infinite-dimensional irreducible representation `π_{S²_q}(B)`. -/
noncomputable def podlesPiB (q : Real) : (Nat → Real × Real) → (Nat → Real × Real) :=
  podlesB (suq2Alpha q) (suq2GammaStar q cOne)

/-- Unique infinite-dimensional irreducible representation `π_{S²_q}(B*)`. -/
noncomputable def podlesPiBs (q : Real) : (Nat → Real × Real) → (Nat → Real × Real) :=
  podlesBs (suq2AlphaStar q) (suq2Gamma q cOne)

/-- Diagonal unitary intertwiner `(U_u ξ)_n = u^n ξ_n`. -/
def diagUnitary (u : Real × Real) (ξ : Nat → Real × Real) (n : Nat) : Real × Real :=
  cMul (cPow u n) (ξ n)

/-! ### States, Finite-Rank Matrix `*`-Algebras, Extremality, and Haar State -/

/-- Vector state `ω_v(T) = ⟨v, T v⟩` on `ℓ²_fin(ℕ)` supported in `{0, ..., N-1}`. -/
def vecState (N : Nat) (v : Nat → Real × Real)
    (T : (Nat → Real × Real) → (Nat → Real × Real)) : Real × Real :=
  innerN N v (T v)

/-- Rank-1 operator `|a⟩⟨b|` on `ℓ²_fin(ℕ)` supported in `{0, ..., N-1}`. -/
def rankOneOp (N : Nat) (a b : Nat → Real × Real) :
    (Nat → Real × Real) → (Nat → Real × Real) :=
  fun ξ n => cMul (innerN N b ξ) (a n)

/-- Concrete `N × N` complex matrix operations (`Nat → Nat → ℂ`, indices `< N`). -/
def matId (i j : Nat) : Real × Real :=
  if i = j then cOne else cZero

/-- Matrix addition. -/
def matAdd (X Y : Nat → Nat → Real × Real) (i j : Nat) : Real × Real :=
  cAdd (X i j) (Y i j)

/-- Matrix scalar multiplication by `c ∈ ℂ`. -/
def matSmul (c : Real × Real) (X : Nat → Nat → Real × Real) (i j : Nat) : Real × Real :=
  cMul c (X i j)

/-- Matrix multiplication on `M_N(ℂ)`. -/
def matMul (N : Nat) (X Y : Nat → Nat → Real × Real) (i j : Nat) : Real × Real :=
  cSum N (fun k => cMul (X i k) (Y k j))

/-- Matrix conjugate transpose `X*`. -/
def matStar (X : Nat → Nat → Real × Real) (i j : Nat) : Real × Real :=
  cConj (X j i)

/-- A state on `M_N(ℂ)`: `ℂ`-linear, normalized (`φ(I) = 1`), and positive (`φ(X* X) ∈ ℝ_{≥ 0}`). -/
def IsMatState (N : Nat) (φ : (Nat → Nat → Real × Real) → Real × Real) : Prop :=
  (∀ X Y, (∀ i j, i < N → j < N → X i j = Y i j) → φ X = φ Y) ∧
  (∀ X Y, φ (matAdd X Y) = cAdd (φ X) (φ Y)) ∧
  (∀ c X, φ (matSmul c X) = cMul c (φ X)) ∧
  φ matId = cOne ∧
  (∀ X, 0 ≤ (φ (matMul N (matStar X) X)).1 ∧ (φ (matMul N (matStar X) X)).2 = 0)

/-- Vector state `ω_v(X) = ∑_{i,j < N} conj(v i) X_{i,j} v j` on `M_N(ℂ)`. -/
def matVecState (N : Nat) (v : Nat → Real × Real) (X : Nat → Nat → Real × Real) : Real × Real :=
  cSum N (fun i => cSum N (fun j => cMul (cConj (v i)) (cMul (X i j) (v j))))

/-- A state on an abstract unital `*`-algebra `(R, 0, 1, +, -, ·, c•, *)`. -/
def IsStarAlgState {R : Type} (radd : R → R → R) (rmul : R → R → R)
    (rsmul : Real × Real → R → R) (rstar : R → R) (rone : R)
    (φ : R → Real × Real) : Prop :=
  (∀ x y, φ (radd x y) = cAdd (φ x) (φ y)) ∧
  (∀ c x, φ (rsmul c x) = cMul c (φ x)) ∧
  φ rone = cOne ∧
  (∀ x, 0 ≤ (φ (rmul (rstar x) x)).1 ∧ (φ (rmul (rstar x) x)).2 = 0)

/-- A `*`-character on a unital `*`-algebra. -/
def IsStarAlgChar {R : Type} (radd : R → R → R) (rmul : R → R → R)
    (rsmul : Real × Real → R → R) (rstar : R → R) (rone : R)
    (χ : R → Real × Real) : Prop :=
  (∀ x y, χ (radd x y) = cAdd (χ x) (χ y)) ∧
  (∀ c x, χ (rsmul c x) = cMul c (χ x)) ∧
  χ rone = cOne ∧
  (∀ x y, χ (rmul x y) = cMul (χ x) (χ y)) ∧
  (∀ x, χ (rstar x) = cConj (χ x))

/-- Exact Haar state moment `h(A^k) = (1 - q²) / (1 - q^{2(k+1)})` on `O(S²_q) ⊆ O(SU_q(2))`. -/
noncomputable def haarMoment (q : Real) (k : Nat) : Real :=
  (1 - q ^ 2) / (1 - q ^ (2 * (k + 1)))

/--
Main theorem (`mo-159949`): Complete classification of irreducible `*`-representations,
generator-level state space, extremal (pure) states, and Haar-state decomposition for
quantum `SU_q(2)` and the standard Podleś sphere `S²_q` (`0 < q < 1`).
-/
theorem main :
    -- Part 1: Quantum SU_q(2) irreducible *-representations (1D characters and π_u family)
    (∀ q : Real, 0 < q → q < 1 →
      (∀ α γ : Real × Real, IsSUq2Char q α γ ↔ γ = cZero ∧ cNormSq α = 1) ∧
      (∀ u : Real × Real, cNormSq u = 1 →
        IsSUq2Rep q (suq2Alpha q) (suq2AlphaStar q) (suq2Gamma q u) (suq2GammaStar q u)) ∧
      (∀ u : Real × Real, cNormSq u = 1 →
        ∀ T : (Nat → Real × Real) → (Nat → Real × Real),
          IsLinearOp T →
          (∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n) →
          (∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q u) T ξ n) →
          ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n)) ∧
      (∀ u v : Real × Real, cNormSq u = 1 → cNormSq v = 1 → u ≠ v →
        ∀ T : (Nat → Real × Real) → (Nat → Real × Real),
          IsLinearOp T →
          (∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n) →
          (∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q v) T ξ n) →
          ∀ k n, T (basisE k) n = cZero)) ∧
    -- Part 2: Standard Podleś sphere S²_q embedding, 1D uniqueness, and unique irreducible π_{S²_q}
    (∀ q : Real, 0 < q → q < 1 →
      (∀ α αs γ γs, IsSUq2Rep q α αs γ γs →
        IsPodlesRep q (podlesA γ γs) (podlesB α γs) (podlesBs αs γ)) ∧
      (∀ A B : Real × Real, IsPodlesChar q A B ↔ A = cZero ∧ B = cZero) ∧
      IsPodlesRep q (podlesPiA q) (podlesPiB q) (podlesPiBs q) ∧
      (∀ u : Real × Real, cNormSq u = 1 →
        (∀ N ξ η, innerN N (diagUnitary u ξ) (diagUnitary u η) = innerN N ξ η) ∧
        (∀ ξ n, diagUnitary (cConj u) (diagUnitary u ξ) n = ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesA (suq2Gamma q u) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
          podlesPiA q ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesB (suq2Alpha q) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
          podlesPiB q ξ n) ∧
        (∀ ξ n, opComp (diagUnitary (cConj u))
            (opComp (podlesBs (suq2AlphaStar q) (suq2Gamma q u)) (diagUnitary u)) ξ n =
          podlesPiBs q ξ n)) ∧
      (∀ T : (Nat → Real × Real) → (Nat → Real × Real),
        IsLinearOp T →
        (∀ ξ n, opComp T (podlesPiA q) ξ n = opComp (podlesPiA q) T ξ n) →
        (∀ ξ n, opComp T (podlesPiBs q) ξ n = opComp (podlesPiBs q) T ξ n) →
        ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n))) ∧
    -- Part 3: Generator-level vector states, sharp moment bounds, and projective uniqueness
    (∀ q : Real, 0 < q → q < 1 →
      ∀ (N : Nat) (v : Nat → Real × Real),
        HasSupport N v → normSqN N v = 1 →
        vecState N v opId = cOne ∧
        (∀ k : Nat, vecState N v (opPow (podlesPiA q) k) =
          cOfReal (rSum N (fun n => cNormSq (v n) * (q ^ (2 * n)) ^ k))) ∧
        (0 ≤ (vecState N v (podlesPiA q)).1 ∧ (vecState N v (podlesPiA q)).1 ≤ 1) ∧
        (∀ k : Nat, (vecState N v (opPow (podlesPiA q) (k + 1))).1 ≤
          (vecState N v (opPow (podlesPiA q) k)).1) ∧
        cNormSq (vecState N v (podlesPiB q)) ≤
          (vecState N v (podlesPiA q)).1 -
            (vecState N v (opComp (podlesPiA q) (podlesPiA q))).1) ∧
    (∀ (N : Nat) (v w : Nat → Real × Real),
      HasSupport N v → HasSupport N w → normSqN N v = 1 → normSqN N w = 1 →
      ((∀ a b, HasSupport N a → HasSupport N b →
          vecState N v (rankOneOp N a b) = vecState N w (rankOneOp N a b)) ↔
        (∃ ζ : Real × Real, cNormSq ζ = 1 ∧ ∀ n, w n = cMul ζ (v n)))) ∧
    -- Part 4: Extremality (Pure State Theorem) for characters and vector states
    (∀ {R : Type} (rone : R) (radd rmul : R → R → R)
      (rsmul : Real × Real → R → R) (rstar : R → R)
      (hmul_one_left : ∀ x, rmul rone x = x)
      (hmul_one_right : ∀ x, rmul x rone = x)
      (hldist : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
      (hrdist : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z))
      (hsmul_mul_left : ∀ c x y, rmul (rsmul c x) y = rsmul c (rmul x y))
      (hsmul_mul_right : ∀ c x y, rmul x (rsmul c y) = rsmul c (rmul x y))
      (hstar_add : ∀ x y, rstar (radd x y) = radd (rstar x) (rstar y))
      (hstar_smul : ∀ c x, rstar (rsmul c x) = rsmul (cConj c) (rstar x))
      (hstar_one : rstar rone = rone)
      (χ φ₁ φ₂ : R → Real × Real) (lam : Real),
      IsStarAlgChar radd rmul rsmul rstar rone χ →
      IsStarAlgState radd rmul rsmul rstar rone φ₁ →
      IsStarAlgState radd rmul rsmul rstar rone φ₂ →
      0 < lam → lam < 1 →
      (∀ x, χ x = cAdd (cSmul lam (φ₁ x)) (cSmul (1 - lam) (φ₂ x))) →
      (∀ x, φ₁ x = χ x) ∧ (∀ x, φ₂ x = χ x)) ∧
    (∀ (N : Nat) (v : Nat → Real × Real),
      normSqN N v = 1 →
      IsMatState N (matVecState N v) ∧
      (∀ (φ₁ φ₂ : (Nat → Nat → Real × Real) → Real × Real) (lam : Real),
        IsMatState N φ₁ → IsMatState N φ₂ → 0 < lam → lam < 1 →
        (∀ X, matVecState N v X = cAdd (cSmul lam (φ₁ X)) (cSmul (1 - lam) (φ₂ X))) →
        (∀ X, φ₁ X = matVecState N v X) ∧ (∀ X, φ₂ X = matVecState N v X))) ∧
    -- Part 5: Exact Haar state moment expansion as a convex combination of pure basis states
    (∀ q : Real, 0 < q → q < 1 →
      (∀ k M : Nat,
        rSum M (fun n => (1 - q ^ 2) * q ^ (2 * n) *
          (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1) =
        haarMoment q k * (1 - q ^ (2 * (k + 1) * M))) ∧
      (∀ k : Nat,
        haarMoment q k =
          (1 - q ^ 2) * (vecState 1 (basisE 0) (opPow (podlesPiA q) k)).1 +
          q ^ 2 * (q ^ (2 * k) * haarMoment q k)) ∧
      (0 < 1 - q ^ 2 ∧ 1 - q ^ 2 < 1) ∧
      (vecState 1 (basisE 0) (podlesPiA q)).1 ≠ q ^ 2 * haarMoment q 1) := by
  sorry

end OMA.S_mo_159949
