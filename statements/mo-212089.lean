import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# MO-212089: Explicit metrics on non-compact Calabi-Yau threefolds

Calabi's ansatz (1979) constructs explicit complete Ricci-flat Kähler (Calabi-Yau) metrics on the
total space of the canonical bundle $K_B$ of any $m$-dimensional Kähler-Einstein Fano manifold $B$,
including in complex dimension $3$ ($m = 2$) both **local $\mathbb{CP}^2$**
($K_{\mathbb{CP}^2} = \mathcal{O}_{\mathbb{CP}^2}(-3)$) and **local $\mathbb{CP}^1 \times \mathbb{CP}^1$**
($K_{\mathbb{CP}^1 \times \mathbb{CP}^1} = \mathcal{O}(-2, -2)$).

In logarithmic fiber-norm coordinate $s = \ln t$, the Kähler potential $\Psi = F(s)$ satisfies
the complex Monge-Ampère Ricci-flatness ODE $(F'(s))^m F''(s) e^{-s} = \frac{1}{m+1}$, solved
explicitly by $F'(s) = (a + e^s)^{1/(m+1)}$ ($a > 0$).

We formalize and prove:
1. For every base dimension $m \ge 1$ and $a > 0$, `calabiF' m a` and `calabiF'' m a` are strictly
   positive, satisfy `HasDerivAt (calabiF' m a) (calabiF'' m a s) s`, solve the exact complex
   Monge-Ampère ODE `(calabiF' m a s) ^ m * calabiF'' m a s * exp (-s) = 1 / (m + 1)`, and have
   divergent radial geodesic length $\int_0^S \sqrt{F''(s)}\,ds \to \infty$ as $S \to \infty$.
2. For **local $\mathbb{CP}^2$** ($m = 2$, complex $3$-fold), the explicit $3 \times 3$ Kähler
   metric matrix `localCP2Metric a z₁ z₂ w` on $\mathbb{C}^2 \times \mathbb{C}^*$ is Hermitian,
   strictly positive-definite on all nonzero $v \in \mathbb{C}^3$, and has constant complex
   Monge-Ampère determinant $\det G = 3$ everywhere (hence Ricci-flat).
3. For **local $\mathbb{CP}^1 \times \mathbb{CP}^1$** ($m = 2$, complex $3$-fold), the explicit
   $3 \times 3$ Kähler metric matrix `localCP1CP1Metric a z₁ z₂ w` on $\mathbb{C}^2 \times \mathbb{C}^*$
   is Hermitian, strictly positive-definite on all nonzero $v \in \mathbb{C}^3$, and has constant
   complex Monge-Ampère determinant $\det G = \frac{4}{3}$ everywhere (hence Ricci-flat).
-/

namespace OMA.S_mo_212089

/-- First derivative `F'(s) = (a + e^s)^{1/(m+1)}` of the Calabi Kähler potential on `K_B`
for an `m`-dimensional Kähler-Einstein Fano base `B`. -/
noncomputable def calabiF' (m : ℕ) (a s : ℝ) : ℝ :=
  (a + Real.exp s) ^ ((1 : ℝ) / ((m : ℝ) + 1))

/-- Second derivative `F''(s) = e^s / ((m+1) (a + e^s)^{m/(m+1)})` of the Calabi potential. -/
noncomputable def calabiF'' (m : ℕ) (a s : ℝ) : ℝ :=
  Real.exp s / (((m : ℝ) + 1) * (a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)))

/-- Explicit `3 × 3` Calabi-Yau Kähler metric matrix on local `ℂP²` (`K_{ℂP²} = O(-3)`)
at `(z₁, z₂, w) ∈ ℂ² × ℂ*`, obtained as `∂∂̄ F(ln ((1 + |z₁|² + |z₂|²)³ |w|²))`. -/
noncomputable def localCP2Metric (a : ℝ) (z₁ z₂ w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let ρ : ℝ := 1 + Complex.normSq z₁ + Complex.normSq z₂
  let s : ℝ := Real.log (ρ ^ 3 * Complex.normSq w)
  let fp : ℂ := ((calabiF' 2 a s : ℝ) : ℂ)
  let fpp : ℂ := ((calabiF'' 2 a s : ℝ) : ℂ)
  let ρc : ℂ := (ρ : ℂ)
  let u : Fin 3 → ℂ := ![3 * star z₁ / ρc, 3 * star z₂ / ρc, w⁻¹]
  let B : Fin 2 → Fin 2 → ℂ := fun i j =>
    match i, j with
    | 0, 0 => 3 * fp * (ρc - star z₁ * z₁) / ρc ^ 2
    | 0, 1 => 3 * fp * (-(star z₁ * z₂)) / ρc ^ 2
    | 1, 0 => 3 * fp * (-(star z₂ * z₁)) / ρc ^ 2
    | 1, 1 => 3 * fp * (ρc - star z₂ * z₂) / ρc ^ 2
  Matrix.of fun i j =>
    (match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => B 0 0
      | ⟨0, _⟩, ⟨1, _⟩ => B 0 1
      | ⟨1, _⟩, ⟨0, _⟩ => B 1 0
      | ⟨1, _⟩, ⟨1, _⟩ => B 1 1
      | _, _ => 0) +
    fpp * u i * star (u j)

/-- Explicit `3 × 3` Calabi-Yau Kähler metric matrix on local `ℂP¹ × ℂP¹` (`K = O(-2, -2)`)
at `(z₁, z₂, w) ∈ ℂ² × ℂ*`, obtained as `∂∂̄ F(ln ((1 + |z₁|²)² (1 + |z₂|²)² |w|²))`. -/
noncomputable def localCP1CP1Metric (a : ℝ) (z₁ z₂ w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let ρ₁ : ℝ := 1 + Complex.normSq z₁
  let ρ₂ : ℝ := 1 + Complex.normSq z₂
  let s : ℝ := Real.log (ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w)
  let fp : ℂ := ((calabiF' 2 a s : ℝ) : ℂ)
  let fpp : ℂ := ((calabiF'' 2 a s : ℝ) : ℂ)
  let u : Fin 3 → ℂ := ![2 * star z₁ / (ρ₁ : ℂ), 2 * star z₂ / (ρ₂ : ℂ), w⁻¹]
  Matrix.of fun i j =>
    (match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 2 * fp / (ρ₁ : ℂ) ^ 2
      | ⟨1, _⟩, ⟨1, _⟩ => 2 * fp / (ρ₂ : ℂ) ^ 2
      | _, _ => 0) +
    fpp * u i * star (u j)

theorem main :
    (∀ (m : ℕ) (a : ℝ), 1 ≤ m → 0 < a →
      (∀ s : ℝ, 0 < calabiF' m a s ∧ 0 < calabiF'' m a s) ∧
      (∀ s : ℝ, HasDerivAt (calabiF' m a) (calabiF'' m a s) s) ∧
      (∀ s : ℝ, (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) = 1 / ((m : ℝ) + 1)) ∧
      (∀ M : ℝ, ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s))) ∧
    (∀ (a : ℝ) (z₁ z₂ w : ℂ), 0 < a → w ≠ 0 →
      (∀ i j : Fin 3, star (localCP2Metric a z₁ z₂ w i j) = localCP2Metric a z₁ z₂ w j i) ∧
      (localCP2Metric a z₁ z₂ w).det = 3 ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * localCP2Metric a z₁ z₂ w i j * v j).re)) ∧
    (∀ (a : ℝ) (z₁ z₂ w : ℂ), 0 < a → w ≠ 0 →
      (∀ i j : Fin 3, star (localCP1CP1Metric a z₁ z₂ w i j) = localCP1CP1Metric a z₁ z₂ w j i) ∧
      (localCP1CP1Metric a z₁ z₂ w).det = (4 / 3 : ℂ) ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 3, ∑ j : Fin 3,
          star (v i) * localCP1CP1Metric a z₁ z₂ w i j * v j).re)) := by
  sorry

end OMA.S_mo_212089
