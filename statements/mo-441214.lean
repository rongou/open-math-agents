import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# MathOverflow 441214: Semi-nonnegative rank-1 Frobenius approximation, KKT optimality, and scale-invariant normalization

For `A : Matrix (Fin m) (Fin n) ℝ`, we consider the semi-nonnegative rank-1 approximation problem
`min_{u ≥ 0, v} ‖A - u vᵀ‖_F²` from MO 441214:
1. **Exact `v`-minimization (`u ≠ 0`)**: `optV A u = (sqNorm u)⁻¹ • (Aᵀ u)` is the unique global
   minimizer of `v ↦ frobSq (A - rankOne u v)`, with exact Pythagorean identity
   `frobSq (A - rankOne u v) = frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u)`
   and reduced objective `frobSq A - sqNorm (Aᵀ u) / sqNorm u`.
2. **Exact KKT characterization & `u ≥ 0` minimization (`v ≠ 0`)**: The closed-form pair
   `optU A v i = max (A v)_i 0 / sqNorm v`, `optMu A v i = 2 * max (-(A v)_i) 0` satisfies the
   KKT system `2 ‖v‖² u - μ = 2 A v`, `u ≥ 0`, `μ ≥ 0`, `μᵀ u = 0`, is the unique KKT solution,
   and satisfies the global optimality identity
   `frobSq (A - rankOne u v) = frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) + ∑ i, optMu A v i * u i`
   for every `u ≥ 0`.
3. **Monotone alternating descent & exact positive-scale invariance**: Every alternating update
   is non-increasing in Frobenius error, and rescaling `u` or `v` by any `c > 0` (such as unit-norm
   normalization to prevent overflow/underflow) leaves every rank-1 iterate strictly invariant.
4. **Exact 1-step rank-1 recovery**: Whenever `A = rankOne u₀ v₀` with `u₀ ≥ 0`, `sqNorm u₀ ≠ 0`,
   and `∑ j, v₀ j * v j > 0`, one KKT `u`-step followed by one `v`-step recovers `A` exactly.
-/

namespace OMA.S_mo_441214

/-- Squared Euclidean norm `∑ i, x i ^ 2` of a real vector. -/
def sqNorm {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, x i ^ 2

/-- Squared Frobenius norm `∑ i, ∑ j, M i j ^ 2` of a real matrix. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2

/-- Rank-1 outer product matrix `u vᵀ`. -/
def rankOne {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Closed-form optimal `v` for fixed `u`: `v* = (‖u‖²)⁻¹ Aᵀ u`. -/
noncomputable def optV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  fun j => A.transpose.mulVec u j / sqNorm u

/-- Closed-form KKT optimal `u ≥ 0` for fixed `v`: `u*_i = max((A v)_i, 0) / ‖v‖²`. -/
noncomputable def optU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i => max (A.mulVec v i) 0 / sqNorm v

/-- Closed-form KKT multiplier `μ*_i = 2 * max(-(A v)_i, 0)` for fixed `v`. -/
noncomputable def optMu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i => 2 * max (-(A.mulVec v i)) 0

theorem main :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      sqNorm u ≠ 0 →
      frobSq (A - rankOne u v) =
        frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) ∧
      frobSq (A - rankOne u (optV A u)) =
        frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u ∧
      frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) ∧
      (frobSq (A - rankOne u v) = frobSq (A - rankOne u (optV A u)) ↔ v = optV A u)) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ),
      sqNorm v ≠ 0 →
      (∀ i : Fin m, 2 * sqNorm v * optU A v i - optMu A v i = 2 * A.mulVec v i) ∧
      (∀ i : Fin m, 0 ≤ optU A v i) ∧
      (∀ i : Fin m, 0 ≤ optMu A v i) ∧
      (∑ i : Fin m, optMu A v i * optU A v i = 0) ∧
      (∀ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i) →
        frobSq (A - rankOne u v) =
          frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
            ∑ i : Fin m, optMu A v i * u i ∧
        frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v)) ∧
      (∀ u μ : Fin m → ℝ,
        (∀ i : Fin m, 2 * sqNorm v * u i - μ i = 2 * A.mulVec v i) →
        (∀ i : Fin m, 0 ≤ u i) →
        (∀ i : Fin m, 0 ≤ μ i) →
        (∑ i : Fin m, μ i * u i = 0) →
        u = optU A v ∧ μ = optMu A v)) ∧
    ((∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
        (∀ i : Fin m, 0 ≤ u i) → sqNorm v ≠ 0 → sqNorm (optU A v) ≠ 0 →
        frobSq (A - rankOne (optU A v) (optV A (optU A v))) ≤
          frobSq (A - rankOne (optU A v) v) ∧
        frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v)) ∧
      (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) (c : ℝ),
        0 < c →
        rankOne (c • u) (c⁻¹ • v) = rankOne u v ∧
        optV A (c • u) = c⁻¹ • optV A u ∧
        optU A (c • v) = c⁻¹ • optU A v ∧
        rankOne (optU A (c • v)) (c • v) = rankOne (optU A v) v)) ∧
    (∀ {m n : ℕ} (u₀ : Fin m → ℝ) (v₀ v : Fin n → ℝ),
      (∀ i : Fin m, 0 ≤ u₀ i) → sqNorm u₀ ≠ 0 → 0 < ∑ j : Fin n, v₀ j * v j →
      let A := rankOne u₀ v₀
      let u₁ := optU A v
      let v₁ := optV A u₁
      rankOne u₁ v₁ = A ∧ frobSq (A - rankOne u₁ v₁) = 0) := by
  sorry

end OMA.S_mo_441214
