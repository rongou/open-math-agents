import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic

/-!
# MathOverflow 387249: Linearized NLS/GP Around a Soliton and Spectrum of the Evolution Operator

We formalize the spectral theory of the linearized Nonlinear Schrödinger / Gross–Pitaevskii
evolution operator `L = [[0, L₀], [-L₁, 0]]` with real symmetric operators `L₀, L₁`:
1. Fourfold Hamiltonian spectral symmetry (`μ, -μ, conj μ, -conj μ`) and exact squared-operator
   eigenvalue reduction `L² = diag(-L₀ L₁, -L₁ L₀)`.
2. Exact kernel decomposition `ker L = ker L₁ × ker L₀`, generalized kernel Jordan chains
   `L (ψ, 0) = (0, φ)` for `φ ∈ ker L₀, L₁ ψ = -φ`, and the Vakhitov–Kolokolov Jordan-chain
   termination criterion: `⟨φ, ψ⟩ ≠ 0` obstructs any Jordan block of size `≥ 3`.
3. Krein-signature energy vanishing (`2 Re(μ) Q_H(u, v) = 0`), the exact spectral product identity
   `⟨v, L₀ v⟩ ⟨u, L₁ u⟩ = -μ² |⟨u, v⟩|²`, automatic orthogonality of nonzero eigenmodes to
   `ker L₀` and `ker L₁`, Weinstein / Grillakis–Shatah–Strauss spectral stability
   (`L₀ ≥ 0` and `L₁ > 0` on `(ker L₀)⊥` implies `Re(μ) = 0`), and the necessary negative-energy
   condition for any unstable eigenvalue (`Re(μ) ≠ 0` with `L₀ ≥ 0` forces `⟨u, L₁ u⟩ < 0`).
4. Concrete `2 × 2` soliton-mode benchmark exhibiting the exact Weinstein stability regime,
   real unstable eigenmode, and Vakhitov–Kolokolov slope sign equivalence when `det L₁ < 0`.
-/

namespace OMA.S_mo_387249

/-- Action of a real `n × n` matrix on a complexified mode `u : Fin n → ℂ`. -/
def mulVecC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ j : Fin n, (A i j : ℂ) * u j

/-- Linearized NLS/GP evolution operator `L (u, v) = (L₀ v, -L₁ u)`. -/
def nlsOp {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (mulVecC L₀ p.2, -mulVecC L₁ p.1)

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ i, conj(u i) * v i` on `ℂⁿ`. -/
def innerC {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, starRingEnd ℂ (u i) * v i

/-- Hamiltonian energy quadratic form `Q_H(u, v) = ⟨u, L₁ u⟩ + ⟨v, L₀ v⟩`. -/
def hamEnergy {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℂ) : ℂ :=
  innerC u (mulVecC L₁ u) + innerC v (mulVecC L₀ v)

/-- Componentwise complex conjugation of a mode `u : Fin n → ℂ`. -/
def conjVec {n : ℕ} (u : Fin n → ℂ) : Fin n → ℂ :=
  fun i => starRingEnd ℂ (u i)

/-- Real symmetry (`Aᵀ = A`). -/
def IsRealSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j = A j i

/-- Positive semidefiniteness (`Re ⟨u, A u⟩ ≥ 0` for all `u ∈ ℂⁿ`). -/
def IsPosSemiDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ u : Fin n → ℂ, 0 ≤ (innerC u (mulVecC A u)).re

/-- Weinstein / Grillakis–Shatah–Strauss coercivity: `L₁ > 0` on `(ker L₀)⊥`. -/
def IsPosDefOnOrthKer {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ u : Fin n → ℂ, u ≠ 0 →
    (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) →
    0 < (innerC u (mulVecC L₁ u)).re

/-- Concrete `2 × 2` real matrix constructor for the soliton-mode benchmark. -/
def mat2R (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

theorem main :
    (∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (u v : Fin n → ℂ),
      nlsOp L₀ L₁ (nlsOp L₀ L₁ (u, v)) = (-mulVecC (L₀ * L₁) u, -mulVecC (L₁ * L₀) v) ∧
      (nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) →
        nlsOp L₀ L₁ (u, -v) = ((-μ) • u, (-μ) • (-v)) ∧
        nlsOp L₀ L₁ (conjVec u, conjVec v) =
          ((starRingEnd ℂ μ) • conjVec u, (starRingEnd ℂ μ) • conjVec v) ∧
        nlsOp L₀ L₁ (conjVec u, -conjVec v) =
          ((-starRingEnd ℂ μ) • conjVec u, (-starRingEnd ℂ μ) • (-conjVec v)) ∧
        mulVecC (L₀ * L₁) u = (-(μ ^ 2)) • u ∧
        mulVecC (L₁ * L₀) v = (-(μ ^ 2)) • v)) ∧
    (∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ),
      IsRealSymm L₀ → IsRealSymm L₁ →
      (∀ u v : Fin n → ℂ, nlsOp L₀ L₁ (u, v) = (0, 0) ↔ mulVecC L₁ u = 0 ∧ mulVecC L₀ v = 0) ∧
      (∀ φ ψ : Fin n → ℂ, mulVecC L₀ φ = 0 → mulVecC L₁ ψ = -φ →
        nlsOp L₀ L₁ (ψ, 0) = (0, φ) ∧ nlsOp L₀ L₁ (nlsOp L₀ L₁ (ψ, 0)) = (0, 0)) ∧
      (∀ φ ψ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ ψ ≠ 0 →
        ¬ ∃ w₁ w₂ : Fin n → ℂ, nlsOp L₀ L₁ (w₁, w₂) = (ψ, 0))) ∧
    (∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ),
      IsRealSymm L₀ → IsRealSymm L₁ →
      ∀ (μ : ℂ) (u v : Fin n → ℂ),
        nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) →
        (((2 * μ.re : ℝ) : ℂ) * hamEnergy L₀ L₁ u v = 0) ∧
        (innerC v (mulVecC L₀ v) * innerC u (mulVecC L₁ u) =
          -(μ ^ 2) * (Complex.normSq (innerC u v) : ℂ)) ∧
        (μ ≠ 0 →
          (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) ∧
          (∀ ψ : Fin n → ℂ, mulVecC L₁ ψ = 0 → innerC ψ v = 0)) ∧
        (IsPosSemiDef L₀ → IsPosDefOnOrthKer L₀ L₁ → (u, v) ≠ (0, 0) → μ.re = 0) ∧
        (IsPosSemiDef L₀ → μ.re ≠ 0 → (u, v) ≠ (0, 0) → (innerC u (mulVecC L₁ u)).re < 0)) ∧
    (∀ (α a b c : ℝ), 0 < α →
      let L₀ := mat2R 0 0 0 α
      let L₁ := mat2R a b b c
      IsRealSymm L₀ ∧ IsRealSymm L₁ ∧ IsPosSemiDef L₀ ∧
      (0 < c →
        IsPosDefOnOrthKer L₀ L₁ ∧
        ∀ (μ : ℂ) (u v : Fin 2 → ℂ),
          nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) → (u, v) ≠ (0, 0) →
          μ.re = 0 ∧ (μ ^ 2 = 0 ∨ μ ^ 2 = -((α * c : ℝ) : ℂ))) ∧
      (∀ r : ℝ, 0 < r → r ^ 2 = α * (-c) →
        ∃ u v : Fin 2 → ℂ, (u, v) ≠ (0, 0) ∧
          nlsOp L₀ L₁ (u, v) = ((r : ℂ) • u, (r : ℂ) • v)) ∧
      (a * c - b ^ 2 < 0 →
        let φ : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
        let ψ : Fin 2 → ℂ := fun i =>
          if i = 0 then ((-c / (a * c - b ^ 2) : ℝ) : ℂ)
          else ((b / (a * c - b ^ 2) : ℝ) : ℂ)
        mulVecC L₀ φ = 0 ∧
        mulVecC L₁ ψ = -φ ∧
        (innerC φ ψ).re = -c / (a * c - b ^ 2) ∧
        (0 < (innerC φ ψ).re ↔ 0 < c))) := by
  sorry

end OMA.S_mo_387249
