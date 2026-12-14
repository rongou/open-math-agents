import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

namespace OMA.S_mo_107468

open scoped BigOperators

/-- Standard complex structure `J₀` on `ℂⁿ`, acting by multiplication by `i`. -/
noncomputable def stdJ {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ :=
  fun j => Complex.I * v j

/-- Standard Euclidean / Kahler Riemannian metric `g₀` on `ℂⁿ`. -/
def stdMetric {n : ℕ} (v w : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((v j).re * (w j).re + (v j).im * (w j).im)

/-- Standard symplectic 2-form `ω₀ = ∑ dx_j ∧ dy_j` on `ℂⁿ`. -/
def stdSymp {n : ℕ} (v w : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((v j).re * (w j).im - (v j).im * (w j).re)

/-- Squared Euclidean norm `‖v‖² = g₀(v, v)` on `ℂⁿ`. -/
def stdNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  stdMetric v v

/-- Dirichlet energy density `e(v₁, v₂) = (‖v₁‖² + ‖v₂‖²) / 2`. -/
noncomputable def energyDensity {n : ℕ} (v₁ v₂ : Fin n → ℂ) : ℝ :=
  (stdNormSq v₁ + stdNormSq v₂) / 2

/-- Induced 2-dimensional area element `dA(v₁, v₂) = √(‖v₁‖²‖v₂‖² - g₀(v₁, v₂)²)`. -/
noncomputable def areaDensity {n : ℕ} (v₁ v₂ : Fin n → ℂ) : ℝ :=
  Real.sqrt (stdNormSq v₁ * stdNormSq v₂ - (stdMetric v₁ v₂) ^ 2)

/-- First partial derivative `∂_s u` of a map `u : ℝ × ℝ → (Fin n → ℂ)`. -/
noncomputable def partialS {n : ℕ} (u : ℝ × ℝ → Fin n → ℂ) (p : ℝ × ℝ) : Fin n → ℂ :=
  fderiv ℝ u p (1, 0)

/-- Second partial derivative `∂_t u` of a map `u : ℝ × ℝ → (Fin n → ℂ)`. -/
noncomputable def partialT {n : ℕ} (u : ℝ × ℝ → Fin n → ℂ) (p : ℝ × ℝ) : Fin n → ℂ :=
  fderiv ℝ u p (0, 1)

/-- First partial derivative `∂_s f` of a scalar function `f : ℝ × ℝ → ℝ`. -/
noncomputable def scalarPartialS (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- Second partial derivative `∂_t f` of a scalar function `f : ℝ × ℝ → ℝ`. -/
noncomputable def scalarPartialT (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- `J₀`-holomorphicity (Cauchy-Riemann equation `∂_s u + J₀ ∂_t u = 0`) on `Ω ⊆ ℝ × ℝ`. -/
def IsJHolomorphic {n : ℕ} (u : ℝ × ℝ → Fin n → ℂ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, partialS u p + stdJ (partialT u p) = 0

/-- Euclidean Laplacian `Δu = ∂_{ss} u + ∂_{tt} u`. -/
noncomputable def laplacian {n : ℕ} (u : ℝ × ℝ → Fin n → ℂ) (p : ℝ × ℝ) : Fin n → ℂ :=
  partialS (partialS u) p + partialT (partialT u) p

/-- Explicit branched holomorphic curve `z ↦ (z², z³)` in `ℂ²` with a critical point at `0`. -/
def cuspCurve (p : ℝ × ℝ) : Fin 2 → ℂ :=
  fun j => if j = 0 then (⟨p.1, p.2⟩ : ℂ) ^ 2 else (⟨p.1, p.2⟩ : ℂ) ^ 3

/--
Complete resolution of MathOverflow 107468 (*J-holomorphic curve as a minimal surface*):
1. **Symplectic calibration / Wirtinger identity (no immersion needed)**: For all `v₁, v₂ ∈ ℂⁿ`
   (including at critical points), `g₀(v₁, v₂) = ω₀(v₁, J₀ v₂)`, `J₀² = -Id`,
   `e(v₁, v₂) = ω₀(v₁, v₂) + ‖v₁ + J₀ v₂‖² / 2`, `ω₀(v₁, v₂) ≤ dA(v₁, v₂) ≤ e(v₁, v₂)`,
   with simultaneous equality iff `v₁ + J₀ v₂ = 0`.
2. **Calibration area minimization without immersion**: For any `J₀`-holomorphic map `u`,
   `dA(u) = u*ω₀` everywhere (including critical points), and for any nonnegative weighted
   sum (Riemann/quadrature approximation) where a competitor `v` has the same symplectic
   area as `u`, `Area(u) = SymplecticArea(u) ≤ Area(v)`.
3. **Harmonicity and zero mean curvature at regular points**: Any `C²` `J₀`-holomorphic map `u`
   on an open set `Ω` satisfies `Δu = 0` and weak conformality everywhere on `Ω`; at every
   regular point (`fderiv ℝ u p ≠ 0`), `du_p` is an injective conformal immersion with positive
   conformal factor `λ = ‖∂_s u(p)‖² > 0` and vanishing mean curvature vector `Δu = 0`.
4. **Monotonicity divergence inequality smoothly across critical points**: For any `C²`
   `J₀`-holomorphic map `u` on an open set `Ω` and any `C¹` radial cutoff `χ : ℝ → ℝ` with
   `χ' ≤ 0`, the divergence of the radial vector field pullback `χ(‖u‖²) g₀(∇u, u)` satisfies
   the exact monotonicity identity and differential inequality
   `div(χ(‖u‖²) g₀(∇u, u)) ≥ 2 (χ(‖u‖²) + ‖u‖² χ'(‖u‖²)) dA(u)`
   pointwise at every `p ∈ Ω`, including critical points — so critical points need not be
   excised and properness in the ball `B(r)` is preserved.
5. **Explicit branched non-immersed holomorphic curve**: `z ↦ (z², z³)` in `ℂ²` is `C²` and
   `J₀`-holomorphic through `0`, has a genuine critical point (`du₀ = 0`, not an immersion),
   and yet on every disk `|z| ≤ R` (mapping `∂D_R` into `∂B(√(R⁴ + R⁶))`) its normalized
   polar area `A(R) = 2 R⁴ + 3 R⁶` (with `A(0) = 0` and `A'(R) = 2 R (4 R² + 9 R⁴)`) satisfies
   `2 (R⁴ + R⁶) ≤ A(R)` and strictly exceeds the flat disk area `R⁴ + R⁶`.
-/
theorem main :
    -- Part 1: Pointwise symplectic calibration / Wirtinger identity (no immersion assumption)
    (∀ (n : ℕ) (v₁ v₂ : Fin n → ℂ),
      stdMetric v₁ v₂ = stdSymp v₁ (stdJ v₂) ∧
      stdJ (stdJ v₁) = -v₁ ∧
      energyDensity v₁ v₂ = stdSymp v₁ v₂ + stdNormSq (v₁ + stdJ v₂) / 2 ∧
      stdSymp v₁ v₂ ≤ areaDensity v₁ v₂ ∧
      areaDensity v₁ v₂ ≤ energyDensity v₁ v₂ ∧
      ((stdSymp v₁ v₂ = areaDensity v₁ v₂ ∧ areaDensity v₁ v₂ = energyDensity v₁ v₂) ↔
        v₁ + stdJ v₂ = 0)) ∧
    -- Part 2: Calibration area minimization (even with critical points)
    (∀ (n : ℕ) (ι : Type*) (s : Finset ι) (w : ι → ℝ) (pts : ι → ℝ × ℝ)
      (u v : ℝ × ℝ → Fin n → ℂ),
      IsJHolomorphic u Set.univ →
      (∀ i ∈ s, 0 ≤ w i) →
      (∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) =
        ∑ i ∈ s, w i * stdSymp (partialS v (pts i)) (partialT v (pts i))) →
      (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
        ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i))) ∧
      (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) ≤
        ∑ i ∈ s, w i * areaDensity (partialS v (pts i)) (partialT v (pts i)))) ∧
    -- Part 3: Harmonicity everywhere + conformal minimal immersion at every regular point
    (∀ (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ),
      IsOpen Ω →
      ContDiffOn ℝ 2 u Ω →
      IsJHolomorphic u Ω →
      ∀ p ∈ Ω,
        laplacian u p = 0 ∧
        stdNormSq (partialS u p) = stdNormSq (partialT u p) ∧
        stdMetric (partialS u p) (partialT u p) = 0 ∧
        (fderiv ℝ u p ≠ 0 →
          Function.Injective (fderiv ℝ u p) ∧ 0 < stdNormSq (partialS u p))) ∧
    -- Part 4: Radial monotonicity divergence inequality holds across critical points
    (∀ (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ) (χ : ℝ → ℝ),
      IsOpen Ω →
      ContDiffOn ℝ 2 u Ω →
      IsJHolomorphic u Ω →
      ContDiff ℝ 1 χ →
      (∀ τ : ℝ, deriv χ τ ≤ 0) →
      let Fs : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q)
      let Ft : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q)
      ∀ p ∈ Ω,
        scalarPartialS Fs p + scalarPartialT Ft p =
          2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
          2 * deriv χ (stdNormSq (u p)) *
            ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2) ∧
        2 * (χ (stdNormSq (u p)) + stdNormSq (u p) * deriv χ (stdNormSq (u p))) *
            areaDensity (partialS u p) (partialT u p) ≤
          scalarPartialS Fs p + scalarPartialT Ft p) ∧
    -- Part 5: Explicit branched holomorphic curve z ↦ (z², z³) with critical point at 0
    (ContDiff ℝ 2 cuspCurve ∧
      IsJHolomorphic cuspCurve Set.univ ∧
      cuspCurve (0, 0) = 0 ∧
      fderiv ℝ cuspCurve (0, 0) = 0 ∧
      (∀ p : ℝ × ℝ,
        areaDensity (partialS cuspCurve p) (partialT cuspCurve p) =
          4 * (p.1 ^ 2 + p.2 ^ 2) + 9 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
        stdNormSq (cuspCurve p) = (p.1 ^ 2 + p.2 ^ 2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) ^ 3) ∧
      (∃ A : ℝ → ℝ,
        A 0 = 0 ∧
        (∀ r : ℝ, HasDerivAt A (2 * r * (4 * r ^ 2 + 9 * r ^ 4)) r) ∧
        (∀ R : ℝ, 0 < R →
          A R = 2 * R ^ 4 + 3 * R ^ 6 ∧
          2 * (R ^ 4 + R ^ 6) ≤ A R ∧
          R ^ 4 + R ^ 6 < A R))) := by
  sorry

end OMA.S_mo_107468
