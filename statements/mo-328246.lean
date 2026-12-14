import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic

namespace OMA.S_mo_328246

noncomputable section

/-- Type `(1,2)` complex tensor `Ψ_{ip}^k` (Christoffel difference `Γ_{ip}^k - Γ̂_{ip}^k`). -/
abbrev Tensor12 (n : ℕ) := Fin n → Fin n → Fin n → ℂ

/-- Type `(1,4)` complex tensor `∇_α R_{i β̄ p}^k` (covariant derivative of Kähler curvature). -/
abbrev Tensor14 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → Fin n → ℂ

/-- Hermitian tensor contraction `g^{j̄ i} g^{q̄ p} g_{k l̄} A_{ip}^k conj(B_{jq}^l)`. -/
def tensorInner {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℂ) (A B : Tensor12 n) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    gInv j i * gInv q p * g k l * A i p k * starRingEnd ℂ (B j q l)

/-- Calabi `C³` quantity `S = |Ψ|_g² = g^{j̄ i} g^{q̄ p} g_{k l̄} Ψ_{ip}^k conj(Ψ_{jq}^l)`. -/
def calabiS {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℂ) (Ψ : Tensor12 n) : ℝ :=
  (tensorInner g gInv Ψ Ψ).re

/-- Twice-raised Ricci tensor `R^{j̄ i} = g^{j̄ a} g^{b̄ i} R_{a b̄}` in matrix form `gInv * Ric * gInv`. -/
def raiseRicci {n : ℕ} (gInv Ric : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  gInv * Ric * gInv

/-- The three Ricci curvature terms in the Calabi `C³` Bochner formula for `Δ S`. -/
def ricciTerms {n : ℕ} (g gInv Ric : Matrix (Fin n) (Fin n) ℂ) (Ψ : Tensor12 n) : ℝ :=
  ((∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      raiseRicci gInv Ric j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) +
   (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      gInv j i * raiseRicci gInv Ric q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) -
   (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      gInv j i * gInv q p * Ric k l * Ψ i p k * starRingEnd ℂ (Ψ j q l))).re

/-- The Bochner expression for `Δ_g S` in the Calabi `C³` estimate. -/
def calabiLaplacianS {n : ℕ} (g gInv Ric : Matrix (Fin n) (Fin n) ℂ)
    (Ψ lapΨ : Tensor12 n) (normGradSq normBarGradSq : ℝ) : ℝ :=
  2 * (tensorInner g gInv lapΨ Ψ).re + normBarGradSq + normGradSq + ricciTerms g gInv Ric Ψ

/-- Rough Laplacian `Δ_g Ψ_{ip}^k = g^{β̄ α} ∇_α (-R_{i β̄ p}^k + R̂_{i β̄ p}^k)`. -/
def lapPsiFromCurv {n : ℕ} (gInv : Matrix (Fin n) (Fin n) ℂ)
    (nablaR nablaRhat : Tensor14 n) : Tensor12 n :=
  fun i p k => ∑ α : Fin n, ∑ β : Fin n, gInv β α * (-nablaR α i β p k + nablaRhat α i β p k)

/-- Covariant derivative of the Ricci endomorphism `∇_i R_p^k = g^{β̄ α} ∇_i R_{α β̄ p}^k`. -/
def nablaRicEndo {n : ℕ} (gInv : Matrix (Fin n) (Fin n) ℂ) (nablaR : Tensor14 n) : Tensor12 n :=
  fun i p k => ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaR i α β p k

/-- Calabi `C³` estimate for Ricci-flat and twisted Kähler-Einstein metrics `Ric_g = -g + h`.
Resolves both questions of MathOverflow 328246:
(1) Q1: By the Kähler second Bianchi identity, `Δ_g Ψ_{ip}^k = -∇_i R_p^k + tr_g(∇ R̂)_{ip}^k`,
    so when `g` is Ricci-flat (or Kähler-Einstein) and `R̂ = 0`, `Δ_g Ψ = 0` and the first term
    `2 Re ⟨Δ_g Ψ, Ψ⟩_g` vanishes identically, leaving `Δ_g S = |∇̄ Ψ|² + |∇ Ψ|²`.
(2) Cutoff goal: Under `Δ_g S ≥ |∇ Ψ|² + |∇̄ Ψ|²`, `|∇ ρ|² ≤ C R⁻²`, `Δ(ρ²) ≥ -C R⁻²`, and
    Cauchy-Schwarz on `⟨∇(ρ²), ∇S⟩`, Young's inequality gives `Δ(ρ² S) ≥ -9 C R⁻² S`
    (restoring the missing `R⁻²` factor).
(3) Q2 sign correction: For `Ric_g = -g + h`, `R^{j̄ i} = -g^{j̄ i} + g^{j̄ a} g^{b̄ i} h_{a b̄}`
    (positive sign on the two raised `h`-terms), yielding the exact decomposition of `ricciTerms`.
(4) Q2 positive estimate: When `0 ≤ h ≤ Λ g` in simultaneous diagonal coordinates, the two raised
    `h`-terms are nonnegative, `ricciTerms ≥ -(1 + Λ) S`, and for any `Δ_g Ψ` (including `-∇h`),
    `Δ_g S ≥ |∇̄ Ψ|² + |∇ Ψ|² - (2 + Λ) S - |Δ_g Ψ|_g²`, achieving `Δ_g S ≥ -C₁ S - C₂`.
(5) Q2 sharpness: Without an upper bound `h ≤ Λ g`, for every `n ≥ 2` and `C₁ : ℝ`, there exist
    positive-definite diagonal Kähler metrics `g, h` and `Ψ` with `S > 0` violating
    `ricciTerms ≥ -C₁ S`. -/
theorem main :
    (∀ (n : ℕ) (g gInv : Matrix (Fin n) (Fin n) ℂ) (nablaR nablaRhat : Tensor14 n)
      (Ψ : Tensor12 n) (normGradSq normBarGradSq : ℝ),
      (∀ α i β p k, nablaR α i β p k = nablaR i α β p k) →
      (∀ i p k,
        lapPsiFromCurv gInv nablaR nablaRhat i p k =
          -nablaRicEndo gInv nablaR i p k +
            ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k) ∧
      ((∀ i p k, nablaRicEndo gInv nablaR i p k = 0) →
        (∀ α i β p k, nablaRhat α i β p k = 0) →
        (∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k = 0) ∧
        calabiLaplacianS g gInv 0 Ψ (lapPsiFromCurv gInv nablaR nablaRhat)
          normGradSq normBarGradSq = normBarGradSq + normGradSq)) ∧
    (∀ (ρ S lapS lapRhoSq gradRhoSq normGradSq normBarGradSq innerGrad C R : ℝ),
      0 ≤ S → 0 ≤ normGradSq → 0 ≤ normBarGradSq → 0 ≤ C → 0 < R →
      lapS ≥ normGradSq + normBarGradSq →
      gradRhoSq ≤ C * R⁻¹ ^ 2 →
      lapRhoSq ≥ -C * R⁻¹ ^ 2 →
      innerGrad ^ 2 ≤ 8 * ρ ^ 2 * gradRhoSq * S * (normGradSq + normBarGradSq) →
      ρ ^ 2 * lapS + S * lapRhoSq + 2 * innerGrad ≥ -(9 * C) * R⁻¹ ^ 2 * S) ∧
    (∀ (n : ℕ) (g gInv h : Matrix (Fin n) (Fin n) ℂ) (Ψ : Tensor12 n),
      gInv * g = 1 → g * gInv = 1 →
      raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv ∧
      ricciTerms g gInv (-g + h) Ψ =
        -calabiS g gInv Ψ +
        ((∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (gInv * h * gInv) j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) +
         (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            gInv j i * (gInv * h * gInv) q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) -
         (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            gInv j i * gInv q p * h k l * Ψ i p k * starRingEnd ℂ (Ψ j q l))).re) ∧
    (∀ (n : ℕ) (μ : Fin n → ℝ) (Λ : ℝ) (Ψ lapΨ : Tensor12 n)
      (normGradSq normBarGradSq : ℝ),
      (∀ i, 0 ≤ μ i) → (∀ i, μ i ≤ Λ) →
      let g : Matrix (Fin n) (Fin n) ℂ := 1;
      let h : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ i : ℂ));
      0 ≤ calabiS g g Ψ ∧
      0 ≤ calabiS g g lapΨ ∧
      ricciTerms g g (-g + h) Ψ ≥ -(1 + Λ) * calabiS g g Ψ ∧
      calabiLaplacianS g g (-g + h) Ψ lapΨ normGradSq normBarGradSq ≥
        normBarGradSq + normGradSq - (2 + Λ) * calabiS g g Ψ - calabiS g g lapΨ) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ C₁ : ℝ,
      ∃ (μ : Fin n → ℝ) (Ψ : Tensor12 n),
        (∀ i, 0 < μ i) ∧
        let g : Matrix (Fin n) (Fin n) ℂ := 1;
        let h : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ i : ℂ));
        0 < calabiS g g Ψ ∧
        ricciTerms g g (-g + h) Ψ < -C₁ * calabiS g g Ψ) := by
  sorry

end

end OMA.S_mo_328246
