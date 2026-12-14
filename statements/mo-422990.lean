import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul

namespace OMA.S_mo_422990

/-!
# Perturbing Metrics with Nonpositive Curvature (`mo-422990`)

Let `(M^n, g)` (`n ≥ 2`) be a compact ball with nonpositive sectional curvature (`K_g ≤ 0`).
Can `g` be perturbed arbitrarily closely in `C^2` to a metric with strictly negative
sectional curvature everywhere?

**Yes — in every dimension `n ≥ 2`, including both `n = 3` and `n = 2`.**
Take any strictly convex function `f` on `M` (e.g. `f(x) = (1/2) d_g(x, p)²`, whose Hessian
satisfies `Hess_g f ≥ g` by the Hessian comparison theorem since `K_g ≤ 0`), and form the
conformal perturbation `g_ε = exp(2 ε f) g` (`ε > 0`). For any `g`-orthonormal 2-plane
`σ = span {e₁, e₂}`:
  `K_{g_ε}(σ) = exp(-2 ε f) (K_g(σ) - ε (⟨e₁, H e₁⟩ + ⟨e₂, H e₂⟩) - ε² (‖∇f‖² - ⟨∇f, e₁⟩² - ⟨∇f, e₂⟩²))`.

1. **Bessel Inequality for Orthonormal 2-Planes**: In every dimension `n`,
   `⟨v, e₁⟩² + ⟨v, e₂⟩² ≤ ⟨v, v⟩`, with exact equality when `n = 2`.
2. **Strict Negativity & Quantitative Bound**: Because `K_g ≤ 0`, `H` is positive definite,
   and the `ε²` coefficient is nonpositive by Bessel's inequality, `K_{g_ε}(σ) < 0` holds for
   every `ε > 0` (with `g_ε → g` as `ε → 0`). In dimension `n = 2`, the `ε²` term vanishes
   identically.
3. **Explicit Witnesses**:
   - **Monkey Saddle (`n = 2`)**: `K_monkey(x, y) = -36 (x² + y²) / (1 + 9 (x² + y²)²)² ≤ 0`
     has an isolated flat point at `(0, 0)`, yet conformal perturbation by `f(x, y) = x² + y²`
     gives strictly negative Gauss curvature everywhere (with `-4 ε < 0` at `(0, 0)`).
   - **Euclidean 3-Ball (`n = 3`)**: Conformal perturbation by `f(x) = (1/2) ‖x‖²` yields
     `K_{g_ε}(x, σ) ≤ -2 ε exp(-ε ‖x‖²) < 0` for every point `x ∈ ℝ³` and every 2-plane `σ`.
-/

/-- Orthonormal 2-frame `(e₁, e₂)` spanning a 2-plane `σ` in `ℝ^n`. -/
def IsOrthonormalPair {n : ℕ} (e₁ e₂ : Fin n → ℝ) : Prop :=
  dotProduct e₁ e₁ = 1 ∧ dotProduct e₂ e₂ = 1 ∧ dotProduct e₁ e₂ = 0

/-- Exact conformal sectional curvature transformation formula for `g_ε = exp(2 ε f) g`
evaluated on a `g`-orthonormal 2-plane `span {e₁, e₂}`, where `K = K_g(σ)`, `H = Hess_g f`,
and `grad = ∇_g f`. -/
noncomputable def conformalSectionalCurv {n : ℕ} (K f ε : ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ) : ℝ :=
  Real.exp (-2 * ε * f) *
    (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
      ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2))

/-- Exact Gauss curvature `K(x, y) = -36 (x² + y²) / (1 + 9 (x² + y²)²)²` of the monkey
saddle `z = x³ - 3 x y²` in `ℝ³`. -/
noncomputable def monkeySaddleCurv (x y : ℝ) : ℝ :=
  -36 * (x ^ 2 + y ^ 2) / (1 + 9 * (x ^ 2 + y ^ 2) ^ 2) ^ 2

/-- Main theorem for `mo-422990`:
1. Bessel inequality for orthonormal 2-frames in every dimension `n`, and exact Parseval
   identity in dimension `n = 2`.
2. Conformal perturbation theorem: for every `n`, `K ≤ 0`, `ε > 0`, strictly positive
   definite Hessian `H`, gradient `grad`, and orthonormal 2-frame `(e₁, e₂)`:
   - `conformalSectionalCurv K f ε H grad e₁ e₂ < 0`;
   - if `∀ u, c * dotProduct u u ≤ dotProduct u (H.mulVec u)` with `c > 0`, then
     `conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f)`;
   - in dimension `n = 2`, the `ε²` term vanishes identically;
   - the conformal factor `Real.exp (2 * ε * f) → 1` as `ε → 0`.
3. Monkey saddle (`n = 2`): `monkeySaddleCurv x y ≤ 0` with `monkeySaddleCurv 0 0 = 0`, yet
   conformal perturbation with `f(x, y) = x² + y²` makes curvature strictly negative
   everywhere and equals `-4 ε` at `(0, 0)`.
4. Euclidean 3-ball (`n = 3`): conformal perturbation with `f(x) = (1/2) ‖x‖²` yields
   `conformalSectionalCurv 0 ((dotProduct x x) / 2) ε 1 x e₁ e₂ ≤ -2 ε exp(-ε ‖x‖²) < 0`. -/
theorem main :
    (∀ {n : ℕ} (v e₁ e₂ : Fin n → ℝ), IsOrthonormalPair e₁ e₂ →
      (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v) ∧
    (∀ (v e₁ e₂ : Fin 2 → ℝ), IsOrthonormalPair e₁ e₂ →
      (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v) ∧
    (∀ {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ),
      K ≤ 0 → 0 < ε → IsOrthonormalPair e₁ e₂ →
      (∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) →
      conformalSectionalCurv K f ε H grad e₁ e₂ < 0) ∧
    (∀ {n : ℕ} (K f ε c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ),
      K ≤ 0 → 0 < ε → IsOrthonormalPair e₁ e₂ →
      (∀ u : Fin n → ℝ, c * dotProduct u u ≤ dotProduct u (H.mulVec u)) →
      conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f)) ∧
    (∀ (K f ε : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (grad e₁ e₂ : Fin 2 → ℝ),
      IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv K f ε H grad e₁ e₂ =
        Real.exp (-2 * ε * f) *
          (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)))) ∧
    (∀ f : ℝ, Filter.Tendsto (fun ε : ℝ => Real.exp (2 * ε * f)) (nhds 0) (nhds 1)) ∧
    ((∀ x y : ℝ, monkeySaddleCurv x y ≤ 0) ∧
      monkeySaddleCurv 0 0 = 0 ∧
      (∀ (x y ε : ℝ) (e₁ e₂ : Fin 2 → ℝ), 0 < ε → IsOrthonormalPair e₁ e₂ →
        conformalSectionalCurv (monkeySaddleCurv x y) (x ^ 2 + y ^ 2) ε
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![2 * x, 2 * y] e₁ e₂ < 0) ∧
      (∀ (ε : ℝ) (e₁ e₂ : Fin 2 → ℝ), IsOrthonormalPair e₁ e₂ →
        conformalSectionalCurv (monkeySaddleCurv 0 0) 0 ε
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![0, 0] e₁ e₂ = -4 * ε)) ∧
    (∀ (ε : ℝ) (x e₁ e₂ : Fin 3 → ℝ), 0 < ε → IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
        -2 * ε * Real.exp (-ε * dotProduct x x) ∧
      conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ < 0) := by
  sorry

end OMA.S_mo_422990
