import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Image of a Nakajima Quiver Variety under the Natural Morphism (MathOverflow 325476)

We formalize the exact geometry and linear algebra of the natural morphism
`π : M_θ(A₁, v, w) → M₀(A₁, v, w)` for type `A₁` Nakajima quiver varieties over any field `K`:

1. **Exact nilpotent-orbit characterizations**:
   - `M₀(A₁, v, w) = {X ∈ M_w(K) | X² = 0, rank(X) ≤ min(v, ⌊w/2⌋)}`.
   - For `v ≤ w`, both stability chambers `M₁^{θ>0}(A₁, v, w)` and `M₁^{θ<0}(A₁, v, w)`
     have exact image `{X ∈ M_w(K) | X² = 0, rank(X) ≤ min(v, w - v)} = M₀(A₁, min(v, w - v), w)`.
   - For `v > w`, both smooth quiver varieties are empty.
2. **Exact surjectivity criterion & stratum nonemptiness**:
   `M₁^{θ>0}(A₁, v, w) = M₀(A₁, v, w)` holds if and only if `2v ≤ w + 1`; moreover, for every
   `2r ≤ w`, the explicit square-zero matrix `stdNilp K w r` realizes rank `r`.
3. **Nakajima reflection duality & Springer fiber characterization**:
   For `v ≤ w`, `M₁^{θ>0}(A₁, v, w) = M₁^{θ<0}(A₁, w - v, w)`, and when `w ≤ 2v` the
   reflected dimension `v' = w - v` yields the surjective setup
   `M₁^{θ>0}(A₁, v, w) = M₁^{θ>0}(A₁, w - v, w) = M₀(A₁, w - v, w)`.
   Furthermore, `X ∈ M₁^{θ>0}(A₁, v, w)` holds if and only if there exists a `v`-dimensional
   subspace `W ⊆ K^w` with `im(X) ⊆ W ⊆ ker(X)` (the `T*Gr(v, w)` Springer description).
4. **Concrete `(v, w) = (4, 6)` and reflected `(2, 6)` benchmark from the problem**:
   `M₀(A₁, 4, 6) = Ō_{222}`, `M₁(A₁, 4, 6) = Ō_{2211} ⊊ Ō_{222}` separated explicitly by
   `stdNilp K 6 3`, and Nakajima reflection to `(2, 6)` gives
   `M₁^{θ>0}(A₁, 4, 6) = M₁^{θ<0}(A₁, 2, 6) = M₀(A₁, 2, 6)`.
-/

namespace OMA.S_mo_325476

/-- Membership in the affine `A₁` quiver variety `M₀(A₁, v, w)`: `X = j * i` for some
`(i, j)` in the moment-map zero locus `i * j = 0`. -/
def InM0 {K : Type*} [Field K] (v w : ℕ) (X : Matrix (Fin w) (Fin w) K) : Prop :=
  ∃ (i : Matrix (Fin v) (Fin w) K) (j : Matrix (Fin w) (Fin v) K),
    i * j = 0 ∧ j * i = X

/-- Membership in the image `M₁^{θ>0}(A₁, v, w) = π(M_{θ>0}(A₁, v, w))`, where `θ > 0`
stability requires `j : K^v → K^w` to be injective. -/
def InM1Pos {K : Type*} [Field K] (v w : ℕ) (X : Matrix (Fin w) (Fin w) K) : Prop :=
  ∃ (i : Matrix (Fin v) (Fin w) K) (j : Matrix (Fin w) (Fin v) K),
    i * j = 0 ∧ j * i = X ∧ Function.Injective j.mulVec

/-- Membership in the image `M₁^{θ<0}(A₁, v, w) = π(M_{θ<0}(A₁, v, w))`, where `θ < 0`
stability requires `i : K^w → K^v` to be surjective. -/
def InM1Neg {K : Type*} [Field K] (v w : ℕ) (X : Matrix (Fin w) (Fin w) K) : Prop :=
  ∃ (i : Matrix (Fin v) (Fin w) K) (j : Matrix (Fin w) (Fin v) K),
    i * j = 0 ∧ j * i = X ∧ Function.Surjective i.mulVec

/-- The square-zero nilpotent orbit closure `Ō_{2^r 1^{w-2r}} = {X ∈ M_w(K) | X² = 0, rank X ≤ r}`. -/
def InNilpOrbitClosure {K : Type*} [Field K] (w r : ℕ) (X : Matrix (Fin w) (Fin w) K) : Prop :=
  X * X = 0 ∧ X.rank ≤ r

/-- Standard square-zero nilpotent matrix `J_{2^r 1^{w-2r}}` with `1`s on `(a, a + r)` for `a < r`. -/
def stdNilp (K : Type*) [Field K] (w r : ℕ) : Matrix (Fin w) (Fin w) K :=
  Matrix.of fun a b => if a.val < r ∧ b.val = a.val + r then (1 : K) else 0

/-- Main theorem for MO-325476: exact nilpotent-orbit characterizations, surjectivity criterion,
Nakajima reflection duality, Springer fiber description, and the `(4, 6) / (2, 6)` benchmark. -/
theorem main :
    -- Part 1: Exact nilpotent-orbit characterizations of M₀, M₁^{θ>0}, and M₁^{θ<0}
    (∀ {K : Type*} [Field K] (v w : ℕ) (X : Matrix (Fin w) (Fin w) K),
      (InM0 v w X ↔ InNilpOrbitClosure w (min v (w / 2)) X) ∧
      (v ≤ w → (InM1Pos v w X ↔ InNilpOrbitClosure w (min v (w - v)) X)) ∧
      (w < v → ¬ InM1Pos v w X) ∧
      (v ≤ w → (InM1Neg v w X ↔ InNilpOrbitClosure w (min v (w - v)) X)) ∧
      (w < v → ¬ InM1Neg v w X) ∧
      (v ≤ w → (InM1Pos v w X ↔ InM1Neg v w X)) ∧
      (v ≤ w → (InM1Pos v w X ↔ InM0 (min v (w - v)) w X))) ∧
    -- Part 2: Exact surjectivity criterion `2v ≤ w + 1` and stratum nonemptiness via `stdNilp`
    (∀ {K : Type*} [Field K] (v w : ℕ),
      ((∀ X : Matrix (Fin w) (Fin w) K, InM1Pos v w X ↔ InM0 v w X) ↔ 2 * v ≤ w + 1) ∧
      (∀ r : ℕ, 2 * r ≤ w →
        stdNilp K w r * stdNilp K w r = 0 ∧ (stdNilp K w r).rank = r)) ∧
    -- Part 3: Nakajima reflection duality and Springer / T*Gr(v, w) fiber characterization
    (∀ {K : Type*} [Field K] (v w : ℕ) (X : Matrix (Fin w) (Fin w) K),
      v ≤ w →
      (InM1Pos v w X ↔ InM1Neg (w - v) w X) ∧
      (w ≤ 2 * v →
        (InM1Pos v w X ↔ InM0 (w - v) w X) ∧
        (InM1Pos (w - v) w X ↔ InM0 (w - v) w X)) ∧
      (InM1Pos v w X ↔
        ∃ W : Submodule K (Fin w → K),
          Module.finrank K W = v ∧
          LinearMap.range X.mulVecLin ≤ W ∧
          W ≤ LinearMap.ker X.mulVecLin)) ∧
    -- Part 4: Concrete `(4, 6)` and reflected `(2, 6)` benchmark from the problem statement
    (∀ {K : Type*} [Field K],
      (∀ X : Matrix (Fin 6) (Fin 6) K, InM0 4 6 X ↔ InNilpOrbitClosure 6 3 X) ∧
      (∀ X : Matrix (Fin 6) (Fin 6) K, InM1Pos 4 6 X ↔ InNilpOrbitClosure 6 2 X) ∧
      (InM0 4 6 (stdNilp K 6 3) ∧ ¬ InM1Pos 4 6 (stdNilp K 6 3)) ∧
      (∀ X : Matrix (Fin 6) (Fin 6) K,
        (InM1Pos 4 6 X ↔ InM1Neg 2 6 X) ∧ (InM1Neg 2 6 X ↔ InM0 2 6 X))) := by
  sorry

end OMA.S_mo_325476
