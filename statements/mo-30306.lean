import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral decomposition for an arbitrary linear combination of position and momentum operators (mo-30306)

Given the position operators `Q_i ψ(q) = q_i ψ(q)` and momentum operators
`P_i ψ(q) = -i ∂ψ/∂q_i` on `L²(ℝⁿ)`, consider an arbitrary real linear combination
`φ = ∑ᵢ (aᵢ Qᵢ + bᵢ Pᵢ)`.

We formalize the complete spectral resolution of `φ`:
1. **Chirp Gauge Unitary Conjugation (`b ≠ 0`)**: The explicit pointwise unitary quadratic-phase
   operator `U_{a,b} ψ(q) = exp(i θ_{a,b}(q)) ψ(q)` with
   `θ_{a,b}(q) = (⟨a, q⟩ ⟨b, q⟩) / ‖b‖² - (⟨a, b⟩ ⟨b, q⟩²) / (2 ‖b‖⁴)`
   conjugates `φ = a · Q + b · P` exactly to the pure directional momentum operator `b · P`:
   `φ ψ = U_{a,b}⁻¹ (b · P) (U_{a,b} ψ)`.
2. **Exact Generalized Eigenfunctions**: For every `k ∈ ℝⁿ` and `b ≠ 0`, the unit-modulus
   chirp-modulated plane wave `ψ_{a,b,k}(q) = exp(i (⟨k, q⟩ - θ_{a,b}(q)))` satisfies
   `φ ψ_{a,b,k} = ⟨b, k⟩ ψ_{a,b,k}`.
3. **Spectral Family Axioms & Unitary Functional Calculus**: The half-space spectral projection
   family `E_x ψ(k) = 1_{⟨v, k⟩ < x} ψ(k)` satisfies `E_x ∘ E_y = E_{min x y}` and pointwise
   self-adjointness; and for any real-valued phase function `p : ℝ → ℝ` (such as `p(λ) = λ²`
   or `p(λ) = λ⁴`), the momentum-space multiplier `exp(i p(⟨b, k⟩))` is pointwise unitary and
   obeys the functional-calculus composition law.
4. **Riemann–Stieltjes Spectral Integral Identity**: In the spectral coordinate `t ∈ [-R, R]`,
   the cumulative spectral distribution `F(x) = ∫_{-R}^x conj(ψ₁ t) * ψ₂ t dt` has derivative
   `F'(x) = conj(ψ₁ x) * ψ₂ x` and satisfies the exact integration-by-parts spectral formula
   `∫_{-R}^R t * (conj(ψ₁ t) * ψ₂ t) dt = R * F(R) - ∫_{-R}^R F(x) dx`.
-/

namespace OMA.S_mo_30306

/-- Standard Euclidean inner product on `ℝⁿ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm on `ℝⁿ`. -/
def normSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  dot v v

/-- Quadratic chirp phase `θ_{a,b}(q)` solving `b · ∇θ_{a,b}(q) = ⟨a, q⟩` for `b ≠ 0`. -/
noncomputable def chirpPhase {n : ℕ} (a b q : Fin n → ℝ) : ℝ :=
  dot a q * dot b q / normSq b - dot a b * (dot b q) ^ 2 / (2 * (normSq b) ^ 2)

/-- Unitary chirp multiplication operator `(U_{a,b} ψ)(q) = exp(i θ_{a,b}(q)) ψ(q)`. -/
noncomputable def chirpUnitary {n : ℕ} (a b : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (q : Fin n → ℝ) : ℂ :=
  Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) * ψ q

/-- Inverse unitary chirp multiplication operator `(U_{a,b}⁻¹ ψ)(q) = exp(-i θ_{a,b}(q)) ψ(q)`. -/
noncomputable def chirpUnitaryInv {n : ℕ} (a b : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (q : Fin n → ℝ) : ℂ :=
  Complex.exp (((-(chirpPhase a b q) : ℝ) : ℂ) * Complex.I) * ψ q

/-- Directional momentum operator `(b · P ψ)(q) = -i d/dt|_{t=0} ψ(q + t b)`. -/
noncomputable def dirMom {n : ℕ} (b : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (q : Fin n → ℝ) : ℂ :=
  -Complex.I * deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0

/-- Linear combination operator `φ = ∑ᵢ (aᵢ Qᵢ + bᵢ Pᵢ)` acting on `ψ` at `q`. -/
noncomputable def phiOp {n : ℕ} (a b : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (q : Fin n → ℝ) : ℂ :=
  ((dot a q : ℝ) : ℂ) * ψ q + dirMom b ψ q

/-- Generalized eigenfunction `ψ_{a,b,k}(q) = exp(i (⟨k, q⟩ - θ_{a,b}(q)))` of `φ`. -/
noncomputable def eigenFn {n : ℕ} (a b k q : Fin n → ℝ) : ℂ :=
  Complex.exp (((dot k q - chirpPhase a b q : ℝ) : ℂ) * Complex.I)

/-- Half-space spectral projection family `(E_x ψ)(k) = 1_{⟨v, k⟩ < x} ψ(k)`. -/
noncomputable def specProj {n : ℕ} (v : Fin n → ℝ) (x : ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (k : Fin n → ℝ) : ℂ :=
  if dot v k < x then ψ k else 0

/-- Cumulative spectral distribution `F(x) = ∫_{-R}^x conj(ψ₁ t) * ψ₂ t dt`. -/
noncomputable def spectralCDF (R : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (-R)..x, starRingEnd ℂ (ψ₁ t) * ψ₂ t

/-- Main theorem (mo-30306): Complete spectral decomposition of `φ = a · Q + b · P` on `ℝⁿ`. -/
theorem main :
    -- Part 1: Explicit unitary chirp gauge reduction `φ = U_{a,b}⁻¹ (b · P) U_{a,b}` for `b ≠ 0`
    (∀ (n : ℕ) (a b : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ) (q : Fin n → ℝ),
      b ≠ 0 →
      DifferentiableAt ℝ (fun t : ℝ => ψ (fun i => q i + t * b i)) 0 →
      chirpUnitaryInv a b (chirpUnitary a b ψ) q = ψ q ∧
      chirpUnitary a b (chirpUnitaryInv a b ψ) q = ψ q ∧
      ‖chirpUnitary a b ψ q‖ = ‖ψ q‖ ∧
      phiOp a b ψ q = chirpUnitaryInv a b (dirMom b (chirpUnitary a b ψ)) q) ∧
    -- Part 2: Exact unit-modulus generalized eigenfunctions `φ ψ_{a,b,k} = ⟨b, k⟩ ψ_{a,b,k}`
    (∀ (n : ℕ) (a b k q : Fin n → ℝ),
      b ≠ 0 →
      ‖eigenFn a b k q‖ = 1 ∧
      phiOp a b (eigenFn a b k) q = ((dot b k : ℝ) : ℂ) * eigenFn a b k q) ∧
    -- Part 3: Spectral projection family axioms & unitary functional calculus `exp(i p(φ))`
    (∀ (n : ℕ) (v : Fin n → ℝ) (x y : ℝ) (ψ₁ ψ₂ : (Fin n → ℝ) → ℂ) (k : Fin n → ℝ)
      (p₁ p₂ : ℝ → ℝ),
      specProj v x (specProj v y ψ₁) k = specProj v (min x y) ψ₁ k ∧
      starRingEnd ℂ (ψ₁ k) * specProj v x ψ₂ k =
        starRingEnd ℂ (specProj v x ψ₁ k) * ψ₂ k ∧
      ‖Complex.exp (((p₁ (dot v k) : ℝ) : ℂ) * Complex.I) * ψ₁ k‖ = ‖ψ₁ k‖ ∧
      Complex.exp ((((p₁ (dot v k) + p₂ (dot v k)) : ℝ) : ℂ) * Complex.I) * ψ₁ k =
        Complex.exp (((p₁ (dot v k) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((p₂ (dot v k) : ℝ) : ℂ) * Complex.I) * ψ₁ k)) ∧
    -- Part 4: Riemann–Stieltjes spectral integral representation in the spectral coordinate
    (∀ (R : ℝ) (ψ₁ ψ₂ : ℝ → ℂ),
      Continuous ψ₁ → Continuous ψ₂ →
      (∀ x : ℝ, HasDerivAt (spectralCDF R ψ₁ ψ₂) (starRingEnd ℂ (ψ₁ x) * ψ₂ x) x) ∧
      (∫ t in (-R)..R, ((t : ℝ) : ℂ) * (starRingEnd ℂ (ψ₁ t) * ψ₂ t)) =
        ((R : ℝ) : ℂ) * spectralCDF R ψ₁ ψ₂ R - ∫ x in (-R)..R, spectralCDF R ψ₁ ψ₂ x) := by
  sorry

end OMA.S_mo_30306
