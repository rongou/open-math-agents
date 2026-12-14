import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectrum of Finite-Band Non-Hermitian Matrices (MO-303773)

We formalize core structural and spectral convergence results for finite-band
non-Hermitian `n × n` complex matrices `A` satisfying `A i j = 0` whenever
`|i - j| > k` (for a fixed bandwidth `k` independent of `n`):

1. **Finite energy density & uniform Gershgorin bound**: For any `k`-band matrix
   with entries bounded by `M`, the normalized Frobenius energy is at most
   `(2k + 1) M^2` and every eigenvalue satisfies the Gershgorin disc bound and
   uniform spectral radius bound `‖λ‖ ≤ (2k + 1) M`, explaining why no
   `n`-dependent rescaling is needed.
2. **Diagonal case (`k = 0`)**: The spectrum of a diagonal matrix is precisely
   its multiset of diagonal entries, and for any finite probability distribution
   of pairwise uncorrelated identically distributed diagonal entries with mean
   `μ` and variance at most `σ^2`, the empirical spectral integral has mean
   squared error at most `σ^2 / n` around `μ`.
3. **Non-Hermitian tridiagonal (`k = 1`) Toeplitz band matrices**: For any
   `b, c > 0` (non-Hermitian whenever `b ≠ c`), all `n` eigenvalues
   `a + 2√(bc) cos((m + 1)π / (n + 1))` are exact, real, and pairwise distinct,
   and their empirical spectral measure converges quantitatively at rate
   `2π L √(bc) / n` to the arcsine spectral distribution on
   `[a - 2√(bc), a + 2√(bc)]` for every `L`-Lipschitz test function.
4. **Non-Hermitian boundary sensitivity (`k = 1`)**: The unperturbed shift
   band matrix has spectrum `{0}`, whereas a corner perturbation `r^n E_{n-1,0}`
   produces eigenvalues `r exp(2π i m / n)` of modulus `r` for all `m < n`.
-/

namespace OMA.S_mo_303773

open scoped BigOperators

/-- A matrix `A : Fin n → Fin n → ℂ` has bandwidth `k` if `A i j = 0` whenever
`|i - j| > k`. -/
def IsBandMatrix {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℂ) : Prop :=
  ∀ i j : Fin n, i.val + k < j.val ∨ j.val + k < i.val → A i j = 0

/-- Matrix-vector product `(A v)_i = ∑_j A_{ij} v_j`. -/
def matMulVec {n : ℕ} (A : Fin n → Fin n → ℂ) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, A i j * v j

/-- `(lam, v)` is an eigenpair of `A` if `v ≠ 0` and `A v = lam • v`. -/
def IsEigenpair {n : ℕ} (A : Fin n → Fin n → ℂ) (lam : ℂ) (v : Fin n → ℂ) : Prop :=
  (∃ i : Fin n, v i ≠ 0) ∧ matMulVec A v = fun i => lam * v i

/-- `lam` is an eigenvalue of `A` if there exists a nonzero eigenvector `v`. -/
def IsEigenvalue {n : ℕ} (A : Fin n → Fin n → ℂ) (lam : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, IsEigenpair A lam v

/-- Normalized Frobenius energy `(1 / n) ∑_{i, j} ‖A_{ij}‖^2`. -/
noncomputable def normalizedFrobeniusEnergy {n : ℕ} (A : Fin n → Fin n → ℂ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2

/-- Empirical spectral mean `(1 / n) ∑_i φ(λ_i)` for a real test function `φ`. -/
noncomputable def empiricalMean {n : ℕ} (evals : Fin n → ℂ) (phi : ℂ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, phi (evals i)

/-- Diagonal `n × n` matrix with diagonal entries `d`. -/
def diagMat {n : ℕ} (d : Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => if i = j then d i else 0

/-- Non-Hermitian tridiagonal (`k = 1`) Toeplitz matrix with diagonal `a`,
superdiagonal `b`, and subdiagonal `c`. -/
def tridiagToeplitz (n : ℕ) (a b c : ℝ) : Fin n → Fin n → ℂ :=
  fun i j =>
    if i.val = j.val then (a : ℂ)
    else if i.val + 1 = j.val then (b : ℂ)
    else if j.val + 1 = i.val then (c : ℂ)
    else 0

/-- Exact `m`-th eigenvalue of `tridiagToeplitz n a b c` for `b, c > 0`. -/
noncomputable def tridiagEigenval (n : ℕ) (a b c : ℝ) (m : Fin n) : ℂ :=
  ((a + 2 * Real.sqrt (b * c) *
      Real.cos (((m.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ)

/-- Limiting arcsine spectral integral `(1 / π) ∫_0^π φ(a + 2√(bc) cos θ) dθ`. -/
noncomputable def arcsineIntegral (a b c : ℝ) (phi : ℂ → ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ theta in (0 : ℝ)..Real.pi,
      phi (((a + 2 * Real.sqrt (b * c) * Real.cos theta : ℝ) : ℂ))

/-- Corner-perturbed upper shift matrix `J_n + eps * E_{n-1, 0}`. -/
def perturbedShift (n : ℕ) (eps : ℂ) : Fin n → Fin n → ℂ :=
  fun i j =>
    if i.val + 1 = j.val then (1 : ℂ)
    else if i.val + 1 = n ∧ j.val = 0 then eps
    else 0

theorem main :
    (∀ {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℂ) (M : ℝ),
      0 < n → 0 ≤ M → IsBandMatrix k A → (∀ i j : Fin n, ‖A i j‖ ≤ M) →
      normalizedFrobeniusEnergy A ≤ (2 * (k : ℝ) + 1) * M ^ 2 ∧
      (∀ lam : ℂ, IsEigenvalue A lam →
        (∃ i : Fin n,
          ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖) ∧
        ‖lam‖ ≤ (2 * (k : ℝ) + 1) * M)) ∧
    (∀ {n : ℕ} (d : Fin n → ℂ),
      IsBandMatrix 0 (diagMat d) ∧
      (∀ lam : ℂ, IsEigenvalue (diagMat d) lam ↔ ∃ i : Fin n, lam = d i)) ∧
    (∀ {n m : ℕ} (w : Fin m → ℝ) (X : Fin m → Fin n → ℂ) (phi : ℂ → ℝ)
      (mu sigmaSq : ℝ),
      0 < n → 0 ≤ sigmaSq →
      (∀ om : Fin m, 0 ≤ w om) → (∑ om : Fin m, w om = 1) →
      (∀ i : Fin n, ∑ om : Fin m, w om * phi (X om i) = mu) →
      (∀ i : Fin n, ∑ om : Fin m, w om * (phi (X om i) - mu) ^ 2 ≤ sigmaSq) →
      (∀ i j : Fin n, i ≠ j →
        ∑ om : Fin m, w om * (phi (X om i) - mu) * (phi (X om j) - mu) = 0) →
      ∑ om : Fin m, w om * (empiricalMean (X om) phi - mu) ^ 2 ≤ sigmaSq / (n : ℝ)) ∧
    (∀ (n : ℕ) (a b c : ℝ),
      0 < n → 0 < b → 0 < c →
      IsBandMatrix 1 (tridiagToeplitz n a b c) ∧
      (∀ m : Fin n, IsEigenvalue (tridiagToeplitz n a b c) (tridiagEigenval n a b c m)) ∧
      Function.Injective (tridiagEigenval n a b c) ∧
      (∀ (phi : ℂ → ℝ) (L : ℝ),
        0 ≤ L → (∀ z w : ℂ, |phi z - phi w| ≤ L * ‖z - w‖) →
        |empiricalMean (tridiagEigenval n a b c) phi - arcsineIntegral a b c phi| ≤
          2 * Real.pi * L * Real.sqrt (b * c) / (n : ℝ))) ∧
    (∀ (n : ℕ), 2 ≤ n →
      IsBandMatrix 1 (perturbedShift n 0) ∧
      (∀ lam : ℂ, IsEigenvalue (perturbedShift n 0) lam ↔ lam = 0) ∧
      (∀ (r : ℝ), 0 < r → ∀ m : Fin n,
        let lam : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (n : ℂ))
        IsEigenvalue (perturbedShift n ((r : ℂ) ^ n)) lam ∧ ‖lam‖ = r)) := by
  sorry

end OMA.S_mo_303773
