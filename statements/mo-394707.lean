import Mathlib.Algebra.Order.Field.Rat

namespace OMA.S_mo_394707

/-- Finite sum of natural numbers over `Fin m`. -/
def finSumNat : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, g =>
      finSumNat m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨m, Nat.lt_succ_self m⟩

/-- Finite sum of rational numbers over `Fin m`. -/
def finSum : (m : Nat) → (Fin m → Rat) → Rat
  | 0, _ => 0
  | m + 1, g =>
      finSum m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨m, Nat.lt_succ_self m⟩

/-- A unital Bratteli diagram specifying an inductive system of finite-dimensional
    matrix algebras `A_n = ⨁_{j : Fin (rank n)} M_{blockDim D n j}(ℂ)` with
    partial multiplicity matrices `mult n : Fin (rank (n + 1)) → Fin (rank n) → Nat`. -/
structure BratteliDiagram where
  rank : Nat → Nat
  dim0 : Fin (rank 0) → Nat
  mult : (n : Nat) → Fin (rank (n + 1)) → Fin (rank n) → Nat

/-- Matrix block dimensions `d_n(j)` at level `n`, determined recursively by
    `d_{n+1}(i) = ∑_j M_n(i, j) * d_n(j)`. -/
def blockDim (D : BratteliDiagram) : (n : Nat) → Fin (D.rank n) → Nat
  | 0 => D.dim0
  | n + 1 => fun i => finSumNat (D.rank n) (fun j => D.mult n i j * blockDim D n j)

/-- A rational tracial state on the level-`n` finite-dimensional `C*`-algebra `A_n`,
    represented by its nonnegative values `weight j = τ(e_j)` on minimal projections
    normalized by `∑_j d_n(j) * weight j = 1`. -/
structure TracialState (D : BratteliDiagram) (n : Nat) where
  weight : Fin (D.rank n) → Rat
  nonneg : ∀ j : Fin (D.rank n), 0 ≤ weight j
  normalized : finSum (D.rank n) (fun j => (blockDim D n j : Rat) * weight j) = 1

/-- The transpose Bratteli pullback map `M_n^T` restricting a level-`(n + 1)` tracial
    weight vector to level `n`: `(ϕ_n^* τ)(j) = ∑_i M_n(i, j) * τ(i)`. -/
def pullbackWeight (D : BratteliDiagram) (n : Nat)
    (w : Fin (D.rank (n + 1)) → Rat) (j : Fin (D.rank n)) : Rat :=
  finSum (D.rank (n + 1)) (fun i => (D.mult n i j : Rat) * w i)

/-- The inverse-limit tracial state space `T(A) = lim← (T(A_n), ϕ_n^*)` of the AF algebra
    associated to a Bratteli diagram `D`. -/
structure AFTracialState (D : BratteliDiagram) where
  level : (n : Nat) → TracialState D n
  compat : ∀ (n : Nat) (j : Fin (D.rank n)),
    pullbackWeight D n (level (n + 1)).weight j = (level n).weight j

/-- The Bratteli diagram of the `2^∞` UHF (CAR) algebra `M_{2^0} → M_{2^1} → M_{2^2} → ⋯`. -/
def uhf2Diagram : BratteliDiagram where
  rank := fun _ => 1
  dim0 := fun _ => 1
  mult := fun _ _ _ => 2

/-- The stationary 2-branch Bratteli diagram for `M_{2^∞} ⊕ M_{2^∞}` with incidence
    matrix `diag(2, 2)` at every level. -/
def twoBranchDiagram : BratteliDiagram where
  rank := fun _ => 2
  dim0 := fun _ => 1
  mult := fun _ i j => if i = j then 2 else 0

/-- `2 × 2` matrices over `ℚ`. -/
abbrev Mat2 := Fin 2 → Fin 2 → Rat

/-- `4 × 4` matrices over `ℚ`. -/
abbrev Mat4 := Fin 4 → Fin 4 → Rat

/-- Trace of a `2 × 2` matrix. -/
def tr2 (A : Mat2) : Rat :=
  finSum 2 (fun i => A i i)

/-- Trace of a `4 × 4` matrix. -/
def tr4 (B : Mat4) : Rat :=
  finSum 4 (fun i => B i i)

/-- Matrix multiplication for `2 × 2` matrices. -/
def mul2 (A B : Mat2) : Mat2 :=
  fun i k => finSum 2 (fun j => A i j * B j k)

/-- Matrix multiplication for `4 × 4` matrices. -/
def mul4 (A B : Mat4) : Mat4 :=
  fun i k => finSum 4 (fun j => A i j * B j k)

/-- Symmetry condition for `2 × 2` matrices. -/
def IsSym2 (A : Mat2) : Prop :=
  ∀ i j : Fin 2, A i j = A j i

/-- Symmetry condition for `4 × 4` matrices. -/
def IsSym4 (B : Mat4) : Prop :=
  ∀ i j : Fin 4, B i j = B j i

/-- Positive semidefiniteness for `2 × 2` matrices via the quadratic form `v^T A v ≥ 0`. -/
def IsPSD2 (A : Mat2) : Prop :=
  ∀ v : Fin 2 → Rat, 0 ≤ finSum 2 (fun i => finSum 2 (fun j => v i * A i j * v j))

/-- Positive semidefiniteness for `4 × 4` matrices via the quadratic form `v^T B v ≥ 0`. -/
def IsPSD4 (B : Mat4) : Prop :=
  ∀ v : Fin 4 → Rat, 0 ≤ finSum 4 (fun i => finSum 4 (fun j => v i * B i j * v j))

/-- Density-matrix state on `M_2`: symmetric, positive semidefinite, and trace `1`. -/
def IsState2 (A : Mat2) : Prop :=
  IsSym2 A ∧ IsPSD2 A ∧ tr2 A = 1

/-- Density-matrix state on `M_4`: symmetric, positive semidefinite, and trace `1`. -/
def IsState4 (B : Mat4) : Prop :=
  IsSym4 B ∧ IsPSD4 B ∧ tr4 B = 1

/-- Pure state on `M_2`: rank-1 projection density matrix (`ρ^2 = ρ` with `tr ρ = 1`). -/
def IsPureState2 (A : Mat2) : Prop :=
  IsState2 A ∧ mul2 A A = A

/-- Pure state on `M_4`: rank-1 projection density matrix (`ρ^2 = ρ` with `tr ρ = 1`). -/
def IsPureState4 (B : Mat4) : Prop :=
  IsState4 B ∧ mul4 B B = B

/-- Dual state restriction (partial trace / block sum) `ϕ^*(B) = B_{11} + B_{22}`
    induced by the multiplicity-2 Bratteli embedding `ϕ : M_2 → M_4, A ↦ diag(A, A)`. -/
def pullbackMat (B : Mat4) : Mat2 :=
  fun i j =>
    B ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ ⟨j.1, Nat.lt_trans j.2 (by decide)⟩ +
    B ⟨i.1 + 2, Nat.add_lt_add_right i.2 2⟩ ⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩

/-- MathOverflow 394707 (*State spaces of AF algebras using Bratteli diagrams*):
    1. Inverse-limit tracial state space of a general Bratteli diagram `D`:
       - The Bratteli pullback `M_n^T` preserves nonnegativity and normalization (mapping
         `TracialState D (n + 1)` into `TracialState D n`) and is affine;
       - The inverse limit `AFTracialState D = lim← T(A_n)` is convex and satisfies the
         universal property of the inverse limit.
    2. Explicit inverse limits for concrete Bratteli diagrams:
       - The `2^∞` UHF diagram has `blockDim = 2^n` and a unique tracial state
         `τ_n(0) = 1 / 2^n` (0-simplex);
       - The 2-branch stationary diagram has tracial state space in bijection with the
         rational 1-simplex `[0, 1]`, with `τ_n = (p / 2^n, (1 - p) / 2^n)`.
    3. Full state space vs. pure state space under the Bratteli embedding `M_2 ↪ M_4`:
       - Full state restriction `pullbackMat : S(M_4) → S(M_2)` preserves states and convex
         combinations (so `S(A) = lim← S(A_n)` is an inverse limit of state spaces);
       - Pure states are NOT preserved by Bratteli restriction: there exists a pure state
         `ρ_4` on `M_4` whose restriction `pullbackMat ρ_4` is not pure and decomposes as
         the midpoint of two distinct pure states on `M_2`. -/
theorem main :
    -- Part 1: General Bratteli inverse system of tracial state simplices
    ((∀ (D : BratteliDiagram) (n : Nat) (τ : TracialState D (n + 1)),
        (∀ j : Fin (D.rank n), 0 ≤ pullbackWeight D n τ.weight j) ∧
        finSum (D.rank n) (fun j => (blockDim D n j : Rat) * pullbackWeight D n τ.weight j) = 1) ∧
     (∀ (D : BratteliDiagram) (n : Nat) (w₁ w₂ : Fin (D.rank (n + 1)) → Rat) (t : Rat)
        (j : Fin (D.rank n)),
        pullbackWeight D n (fun i => t * w₁ i + (1 - t) * w₂ i) j =
          t * pullbackWeight D n w₁ j + (1 - t) * pullbackWeight D n w₂ j) ∧
     (∀ (D : BratteliDiagram) (σ₁ σ₂ : AFTracialState D) (t : Rat),
        0 ≤ t → t ≤ 1 →
        ∃ σ : AFTracialState D, ∀ (n : Nat) (j : Fin (D.rank n)),
          (σ.level n).weight j =
            t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j) ∧
     (∀ (D : BratteliDiagram) (X : Type)
        (f : (n : Nat) → X → TracialState D n),
        (∀ (n : Nat) (x : X) (j : Fin (D.rank n)),
          pullbackWeight D n (f (n + 1) x).weight j = (f n x).weight j) →
        ∃ u : X → AFTracialState D,
          (∀ (x : X) (n : Nat), (u x).level n = f n x) ∧
          (∀ (u' : X → AFTracialState D),
            (∀ (x : X) (n : Nat), (u' x).level n = f n x) → u' = u))) ∧
    -- Part 2: Concrete UHF (unique trace) and 2-branch (1-simplex of traces) diagrams
    ((∀ n : Nat, blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ = 2 ^ n) ∧
     (∃ σ : AFTracialState uhf2Diagram,
        (∀ n : Nat, (σ.level n).weight ⟨0, Nat.zero_lt_one⟩ = (1 : Rat) / ((2 ^ n : Nat) : Rat)) ∧
        (∀ σ' : AFTracialState uhf2Diagram, σ' = σ)) ∧
     (∀ p : Rat, 0 ≤ p → p ≤ 1 →
        ∃ σ : AFTracialState twoBranchDiagram,
          (∀ n : Nat,
            (σ.level n).weight ⟨0, Nat.zero_lt_two⟩ = p / ((2 ^ n : Nat) : Rat) ∧
            (σ.level n).weight ⟨1, Nat.lt_succ_self 1⟩ = (1 - p) / ((2 ^ n : Nat) : Rat)) ∧
          (∀ σ' : AFTracialState twoBranchDiagram,
            (σ'.level 0).weight ⟨0, Nat.zero_lt_two⟩ = p → σ' = σ))) ∧
    -- Part 3: Full state space pullback vs. failure of pure-state preservation
    ((∀ B : Mat4, IsState4 B → IsState2 (pullbackMat B)) ∧
     (∀ (B₁ B₂ : Mat4) (t : Rat) (i j : Fin 2),
        pullbackMat (fun a b => t * B₁ a b + (1 - t) * B₂ a b) i j =
          t * pullbackMat B₁ i j + (1 - t) * pullbackMat B₂ i j) ∧
     (∃ (ρ₄ : Mat4) (P₁ P₂ : Mat2),
        IsPureState4 ρ₄ ∧
        ¬ IsPureState2 (pullbackMat ρ₄) ∧
        IsPureState2 P₁ ∧ IsPureState2 P₂ ∧ P₁ ≠ P₂ ∧
        ∀ i j : Fin 2, pullbackMat ρ₄ i j = (1 / 2 : Rat) * P₁ i j + (1 / 2 : Rat) * P₂ i j)) := by
  sorry

end OMA.S_mo_394707
