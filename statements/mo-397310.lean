import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace OMA.S_mo_397310

/-!
# Analytic Isometric Embedding of Arbitrarily Large Hyperbolic Disks via Dini's Surface (`mo-397310`)

Hilbert's theorem forbids a complete isometric immersion of the full hyperbolic plane `ℍ²`
into `ℝ³`, yet Dini's surface provides an explicit real-analytic isometric embedding into `ℝ³`
of hyperbolic wedges `W_{a,b} = {(x, y) ∈ ℍ² | 0 < x < (a / b) y}` (`a, b > 0`, `a² + b² = 1`),
which contain hyperbolic disks of arbitrarily large finite radius `R > 0` as `b → 0⁺`.

We formalize:
1. Exact partial derivatives (`HasDerivAt`) and first fundamental form `(E, F, G)` of Dini's
   surface `X_{a,b}(u, v)` on `ℝ × (0, π / 2)`, with `E G - F² = a² (a² + b²) cos² v > 0`.
2. Global injectivity of `X_{a,b}` on `ℝ × (0, π / 2)` (so `X_{a,b}` is an embedding).
3. Explicit analytic bijection `Φ_{a,b} : ℝ × (0, π / 2) → W_{a,b} ⊂ ℍ²` whose pullback of
   the upper half-plane hyperbolic metric `(dx² + dy²) / y²` matches the induced Euclidean
   metric `‖X_u du + X_v dv‖²` on `ℝ³` identically when `a² + b² = 1`.
4. For every finite radius `R > 0`, existence of `a, b > 0` (`a² + b² = 1`) and a center
   `p₀ ∈ W_{a,b}` such that the entire hyperbolic disk `B_{ℍ²}(p₀, R)` lies inside `W_{a,b}`.
-/

/-- Standard Euclidean dot product on `ℝ³`. -/
def vecDot3 (p q : Fin 3 → ℝ) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- Dini's surface parameterization `X_{a,b}(u, v) ∈ ℝ³`. -/
noncomputable def diniSurface (a b u v : ℝ) : Fin 3 → ℝ :=
  ![a * Real.cos u * Real.sin v,
    a * Real.sin u * Real.sin v,
    a * (Real.cos v + Real.log (Real.tan (v / 2))) + b * u]

/-- Partial derivative `∂_u X_{a,b}(u, v)` of Dini's surface. -/
noncomputable def diniDu (a b u v : ℝ) : Fin 3 → ℝ :=
  ![-(a * Real.sin u * Real.sin v),
    a * Real.cos u * Real.sin v,
    b]

/-- Partial derivative `∂_v X_{a,b}(u, v)` of Dini's surface. -/
noncomputable def diniDv (a u v : ℝ) : Fin 3 → ℝ :=
  ![a * Real.cos u * Real.cos v,
    a * Real.sin u * Real.cos v,
    a * (Real.cos v ^ 2 / Real.sin v)]

/-- Logarithmic radial coordinate `ρ(u, v)` for the hyperbolic isometry on Dini's surface. -/
noncomputable def diniRho (a b u v : ℝ) : ℝ :=
  b * u + a * Real.log (Real.tan (v / 2)) -
    (1 / 2) * Real.log ((1 - a * Real.cos v) / (1 + a * Real.cos v))

/-- Explicit analytic isometry `Φ_{a,b} : ℝ × (0, π / 2) → ℍ²` onto a hyperbolic wedge. -/
noncomputable def diniToH2 (a b u v : ℝ) : ℝ × ℝ :=
  let D := Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)
  (Real.exp (diniRho a b u v) * (a * Real.sin v / D),
   Real.exp (diniRho a b u v) * (b / D))

/-- Hyperbolic wedge `W_{a,b} = {(x, y) ∈ ℍ² | 0 < x < (a / b) y}` in the upper half-plane. -/
def inHyperbolicWedge (a b : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.2 ∧ 0 < p.1 ∧ b * p.1 < a * p.2

/-- Open hyperbolic disk of radius `R` centered at `p₀` in the upper half-plane `ℍ²`. -/
noncomputable def inHyperbolicDisk (p₀ p : ℝ × ℝ) (R : ℝ) : Prop :=
  0 < p.2 ∧ 1 + ((p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2) / (2 * p.2 * p₀.2) < Real.cosh R

theorem main :
    -- (1) Exact partial derivatives, first fundamental form, and regularity of Dini's surface
    (∀ (a b u v : ℝ), 0 < a → 0 < b → 0 < v → v < Real.pi / 2 →
      (∀ i : Fin 3, HasDerivAt (fun u' => diniSurface a b u' v i) (diniDu a b u v i) u) ∧
      (∀ i : Fin 3, HasDerivAt (fun v' => diniSurface a b u v' i) (diniDv a u v i) v) ∧
      vecDot3 (diniDu a b u v) (diniDu a b u v) = a ^ 2 * Real.sin v ^ 2 + b ^ 2 ∧
      vecDot3 (diniDu a b u v) (diniDv a u v) = a * b * Real.cos v ^ 2 / Real.sin v ∧
      vecDot3 (diniDv a u v) (diniDv a u v) = a ^ 2 * Real.cos v ^ 2 / Real.sin v ^ 2 ∧
      vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
        vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 =
        a ^ 2 * (a ^ 2 + b ^ 2) * Real.cos v ^ 2 ∧
      0 < vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
        vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2) ∧
    -- (2) Global injectivity of Dini's surface on `ℝ × (0, π / 2)`
    (∀ (a b u₁ v₁ u₂ v₂ : ℝ), 0 < a → 0 < b →
      0 < v₁ → v₁ < Real.pi / 2 → 0 < v₂ → v₂ < Real.pi / 2 →
      diniSurface a b u₁ v₁ = diniSurface a b u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) ∧
    -- (3) Explicit analytic bijection `ℝ × (0, π / 2) ≃ W_{a,b}` pulling back the hyperbolic metric
    (∀ (a b : ℝ), 0 < a → 0 < b → a ^ 2 + b ^ 2 = 1 →
      (∀ (u v : ℝ), 0 < v → v < Real.pi / 2 → inHyperbolicWedge a b (diniToH2 a b u v)) ∧
      (∀ p : ℝ × ℝ, inHyperbolicWedge a b p →
        ∃! uv : ℝ × ℝ, (0 < uv.2 ∧ uv.2 < Real.pi / 2) ∧ diniToH2 a b uv.1 uv.2 = p) ∧
      (∀ (u v : ℝ), 0 < v → v < Real.pi / 2 →
        ∃ (xu xv yu yv : ℝ),
          HasDerivAt (fun u' => (diniToH2 a b u' v).1) xu u ∧
          HasDerivAt (fun v' => (diniToH2 a b u v').1) xv v ∧
          HasDerivAt (fun u' => (diniToH2 a b u' v).2) yu u ∧
          HasDerivAt (fun v' => (diniToH2 a b u v').2) yv v ∧
          ∀ (du dv : ℝ),
            ((xu * du + xv * dv) ^ 2 + (yu * du + yv * dv) ^ 2) / (diniToH2 a b u v).2 ^ 2 =
              vecDot3
                (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
                (fun i => du * diniDu a b u v i + dv * diniDv a u v i))) ∧
    -- (4) Arbitrarily large hyperbolic disks lie inside `W_{a,b}`
    (∀ (R : ℝ), 0 < R →
      ∃ (a b : ℝ) (p₀ : ℝ × ℝ),
        0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧
        inHyperbolicWedge a b p₀ ∧
        ∀ p : ℝ × ℝ, inHyperbolicDisk p₀ p R → inHyperbolicWedge a b p) := by
  sorry

end OMA.S_mo_397310
