import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_410121

/-!
Formalization of MathOverflow 410121:
"What is the 'correct' notion of a perfect graded commutative algebra?"

We formalize from first principles:
1. **Collapse of the naive non-dg positively graded analogue**:
   For any positively graded commutative algebra `Ā = ⨁_{k ≥ 1} A_k`,
   the naive dual of perfection (`Ā = Ā²`, equivalently every graded algebra
   homomorphism into a square-zero algebra vanishes) forces `Ā = 0` identically.
2. **Koszul Duality via Chevalley-Eilenberg Cochains**:
   For any concrete finite-dimensional Lie algebra `L` over `ℚ` on `Fin n`
   (structure constants `c : Fin n → Fin n → Fin n → ℚ` satisfying antisymmetry
   and the Jacobi identity):
   - The Chevalley-Eilenberg differentials satisfy `d₂ ∘ d₁ = 0`.
   - `L` is perfect (`[L, L] = L`, i.e., `Lᵃᵇ = 0`) if and only if every Lie
     homomorphism `L → ℚ_ab` is zero, if and only if its Koszul dual CDGA
     `C*(L)` has no nonzero closed indecomposables (`H¹_CE(L) = ker(d₁) = 0`).
3. **General CDGA Notion of Perfection & Universal Property**:
   For an augmented commutative dg algebra `(A, d)`, `A` is *perfect*
   (`ker(d) ∩ Ā ⊆ Ā²`, i.e., every closed element of the augmentation ideal is
   decomposable) if and only if every CDGA morphism `f : B → A` from a CDGA `B`
   with zero differential (`d_B = 0`) vanishes on indecomposables (`im(f) ⊆ Ā²`).
4. **Concrete Witnesses**:
   - `sl₂(ℚ)` is a 3-dimensional perfect Lie algebra whose Koszul dual `C*(sl₂)`
     satisfies `IsPerfectCE sl2` (`H¹_CE(sl₂) = 0`).
   - The 3-dimensional Heisenberg Lie algebra `h₃(ℚ)` is non-abelian yet not
     perfect, and `C*(h₃)` has nonzero closed indecomposables (`¬IsPerfectCE heis3`).
-/

-- ============================================================================
-- Part 1: Positively graded commutative algebras (naive non-dg collapse)
-- ============================================================================

/-- A positively graded algebra `Ā = ⨁_{k ≥ 1} A_k`, indexed by `k : Nat`
representing degree `k + 1`, so multiplication maps `A_i × A_j → A_{i + j + 1}`. -/
structure PosGradedAlg where
  carrier : Nat → Type
  zero : (k : Nat) → carrier k
  add : (k : Nat) → carrier k → carrier k → carrier k
  mul : {i j : Nat} → carrier i → carrier j → carrier (i + j + 1)
  add_zero : ∀ k (x : carrier k), add k x (zero k) = x
  mul_zero_left : ∀ {i j} (y : carrier j), mul (zero i) y = zero (i + j + 1)

/-- Elements of the square ideal `Ā²` in degree `k + 1`. -/
inductive InGradedSq (A : PosGradedAlg) : (k : Nat) → A.carrier k → Prop
  | zero (k : Nat) : InGradedSq A k (A.zero k)
  | add_mul {i j k : Nat} (h : i + j + 1 = k) (a : A.carrier i) (b : A.carrier j)
      (u : A.carrier k) (hu : InGradedSq A k u) :
      InGradedSq A k (A.add k (h ▸ A.mul a b) u)

/-- A graded homomorphism from `A` to a square-zero graded abelian group `M`
(where all products in `M` are `0`). -/
structure SqZeroGradedHom (A : PosGradedAlg) (M : Nat → Type) (zM : ∀ k, M k)
    (addM : ∀ k, M k → M k → M k) where
  toFun : (k : Nat) → A.carrier k → M k
  map_zero : ∀ k, toFun k (A.zero k) = zM k
  map_add : ∀ k x y, toFun k (A.add k x y) = addM k (toFun k x) (toFun k y)
  map_mul : ∀ {i j} (x : A.carrier i) (y : A.carrier j),
    toFun (i + j + 1) (A.mul x y) = zM (i + j + 1)

-- ============================================================================
-- Part 2: Finite-dimensional Lie algebras over ℚ and Chevalley-Eilenberg CDGA
-- ============================================================================

/-- Sum of a function `Fin n → ℚ`. -/
def sumFin : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

/-- Standard dot product on `ℚⁿ`. -/
def dot {n : Nat} (u v : Fin n → Rat) : Rat :=
  sumFin (fun i => u i * v i)

/-- Concrete finite-dimensional Lie algebra on `ℚⁿ` given by structure constants
`c i j k` (so `[e_i, e_j] = ∑_k c i j k · e_k`). -/
structure FinLieAlg (n : Nat) where
  c : Fin n → Fin n → Fin n → Rat
  antisymm : ∀ i j k, c i j k = -(c j i k)
  jacobi : ∀ i j k l,
    sumFin (fun m => c i j m * c m k l + c j k m * c m i l + c k i m * c m j l) = 0

/-- The bracket vector `[e_i, e_j] ∈ ℚⁿ`. -/
def bracketVec {n : Nat} (L : FinLieAlg n) (i j : Fin n) : Fin n → Rat :=
  fun k => L.c i j k

/-- Membership in the derived subalgebra `[L, L] = span { [e_i, e_j] }`. -/
inductive InDerived {n : Nat} (L : FinLieAlg n) : (Fin n → Rat) → Prop
  | zero : InDerived L (fun _ => 0)
  | add_bracket (i j : Fin n) (r : Rat) (u : Fin n → Rat) (hu : InDerived L u) :
      InDerived L (fun k => r * bracketVec L i j k + u k)

/-- `L` is a perfect Lie algebra: `[L, L] = L` (equivalently `Lᵃᵇ = 0`). -/
def IsPerfectLie {n : Nat} (L : FinLieAlg n) : Prop :=
  ∀ v : Fin n → Rat, InDerived L v

/-- A Lie algebra homomorphism `L → ℚ_ab` (linear functional vanishing on `[L, L]`). -/
def IsAbelianLieHom {n : Nat} (L : FinLieAlg n) (α : Fin n → Rat) : Prop :=
  ∀ i j : Fin n, dot α (bracketVec L i j) = 0

/-- Chevalley-Eilenberg differential `d₁ : C¹(L) → C²(L)`. -/
def ceD1 {n : Nat} (L : FinLieAlg n) (α : Fin n → Rat) (i j : Fin n) : Rat :=
  -(dot α (bracketVec L i j))

/-- Chevalley-Eilenberg differential `d₂ : C²(L) → C³(L)`. -/
def ceD2 {n : Nat} (L : FinLieAlg n) (ω : Fin n → Fin n → Rat) (i j k : Fin n) : Rat :=
  -(sumFin (fun m => ω m k * L.c i j m + ω m i * L.c j k m + ω m j * L.c k i m))

/-- Koszul-dual perfection of `C*(L)`: no nonzero closed indecomposables (`H¹_CE(L) = 0`). -/
def IsPerfectCE {n : Nat} (L : FinLieAlg n) : Prop :=
  ∀ α : Fin n → Rat, (∀ i j, ceD1 L α i j = 0) → ∀ i, α i = 0

-- ============================================================================
-- Part 3: General Augmented CDGA Perfection & Universal Property
-- ============================================================================

/-- Augmentation ideal `Ā` of an augmented commutative dg algebra `(A, d)`. -/
structure AugCDGA where
  I : Type
  zero : I
  add : I → I → I
  mul : I → I → I
  d : I → I
  add_zero : ∀ x, add x zero = x
  mul_zero_left : ∀ x, mul zero x = zero
  mul_zero_right : ∀ x, mul x zero = zero
  d_zero : d zero = zero
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_mul : ∀ x y, d (mul x y) = add (mul (d x) y) (mul x (d y))

/-- Decomposable elements `Ā² ⊆ Ā` of an augmented CDGA. -/
inductive InIdealSq (A : AugCDGA) : A.I → Prop
  | zero : InIdealSq A A.zero
  | add_mul (x y u : A.I) (hu : InIdealSq A u) : InIdealSq A (A.add (A.mul x y) u)

/-- An augmented CDGA is *perfect* if every `d`-closed element of `Ā` is
decomposable (`ker(d) ∩ Ā ⊆ Ā²`), i.e., there are no nonzero closed indecomposables. -/
def IsPerfectCDGA (A : AugCDGA) : Prop :=
  ∀ x : A.I, A.d x = A.zero → InIdealSq A x

/-- Morphism of augmented CDGAs on augmentation ideals. -/
structure AugCDGAHom (B A : AugCDGA) where
  toFun : B.I → A.I
  map_zero : toFun B.zero = A.zero
  map_add : ∀ x y, toFun (B.add x y) = A.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (B.mul x y) = A.mul (toFun x) (toFun y)
  map_d : ∀ x, toFun (B.d x) = A.d (toFun x)

-- ============================================================================
-- Part 4: Concrete Witnesses: sl₂(ℚ) and Heisenberg h₃(ℚ)
-- ============================================================================

/-- Structure constants of `sl₂(ℚ)` on basis `(H, E, F) = (0, 1, 2)`:
`[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`. -/
def sl2Const : Fin 3 → Fin 3 → Fin 3 → Rat
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -2
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => -1
  | _, _, _ => 0

/-- Structure constants of the 3-dimensional Heisenberg Lie algebra `h₃(ℚ)` on
basis `(X, Y, Z) = (0, 1, 2)`: `[X, Y] = Z`, all other brackets zero. -/
def heis3Const : Fin 3 → Fin 3 → Fin 3 → Rat
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => -1
  | _, _, _ => 0

theorem main :
    -- (1) Collapse of naive non-dg positively graded perfection
    (∀ A : PosGradedAlg,
      ((∀ k x, InGradedSq A k x) ↔ (∀ k (x : A.carrier k), x = A.zero k)) ∧
      (∀ (M : Nat → Type) (zM : ∀ k, M k) (addM : ∀ k, M k → M k → M k),
        (∀ k y, addM k (zM k) y = y) →
        ∀ (f : SqZeroGradedHom A M zM addM) k x, InGradedSq A k x → f.toFun k x = zM k)) ∧
    -- (2) Chevalley-Eilenberg Koszul Duality for Finite-Dimensional Lie Algebras
    (∀ (n : Nat) (L : FinLieAlg n),
      (∀ (α : Fin n → Rat) (i j k : Fin n), ceD2 L (ceD1 L α) i j k = 0) ∧
      (IsPerfectLie L ↔ (∀ α : Fin n → Rat, IsAbelianLieHom L α → ∀ i, α i = 0)) ∧
      (IsPerfectLie L ↔ IsPerfectCE L)) ∧
    -- (3) General CDGA Perfection & Universal Property
    (∀ A : AugCDGA,
      IsPerfectCDGA A ↔
        (∀ (B : AugCDGA), (∀ b : B.I, B.d b = B.zero) →
          ∀ (f : AugCDGAHom B A) (b : B.I), InIdealSq A (f.toFun b))) ∧
    -- (4) Concrete Witnesses: sl₂(ℚ) is perfect (H¹_CE = 0), h₃(ℚ) is non-abelian & non-perfect (H¹_CE ≠ 0)
    ((∃ L : FinLieAlg 3, L.c = sl2Const ∧ IsPerfectLie L ∧ IsPerfectCE L) ∧
     (∃ L : FinLieAlg 3, L.c = heis3Const ∧ (∃ i j k, L.c i j k ≠ 0) ∧
       ¬IsPerfectLie L ∧ ¬IsPerfectCE L)) := by
  sorry

end OMA.S_mo_410121
