import Mathlib

/-!
# Analytic continuation of a Gaussian electrostatic potential

Source: https://mathoverflow.net/questions/130484

We normalize the unit Gaussian potential to have value 1 at the origin by
dividing the Coulomb integral by 2π.
-/

namespace OMA.S_mo_130484

open MeasureTheory Set
open scoped Interval

/-- The continuous extension of the quotient of the Gaussian error function by its
argument, in the normalization used above. -/
noncomputable def realProfile (r : ℝ) : ℝ :=
  if r = 0 then 1 else (∫ t in (0 : ℝ)..r, Real.exp (-(t ^ 2))) / r

/-- The radicand obtained by substituting an imaginary observation coordinate. -/
noncomputable def radicand (s : ℝ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  (p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 + ((p.2 : ℂ) - (s : ℂ) * Complex.I) ^ 2

/-- The direct substitution integral uses the principal square root and a real
integration domain. The factor (2π) normalizes the potential. -/
noncomputable def insertedKernel (s : ℝ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  (Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)) : ℂ) /
    ((2 * Real.pi : ℝ) * radicand s p ^ ((1 : ℂ) / 2))

/-- The real observation and source space, with the Euclidean product norm. -/
abbrev Space := WithLp 2 (ℂ × ℝ)

/-- Real coordinates in the Coulomb integral. -/
noncomputable def point (x y z : ℝ) : Space := WithLp.toLp 2 (⟨x, y⟩, z)

/-- The real Coulomb potential with the kernel (1/|x-y|) and Lebesgue volume. -/
noncomputable def potential (ρ : Space → ℝ) (x : Space) : ℝ :=
  ∫ p, ρ p / ‖x - p‖

/-- The radial Gaussian density with amplitude `b` and inverse length `a`. -/
noncomputable def gaussianCharge (b a : ℝ) (x : Space) : ℝ :=
  b * Real.exp (-(a ^ 2 * ‖x‖ ^ 2))

/-- A composite left-endpoint rule for the Gaussian continuation. -/
noncomputable def gaussianQuadrature (q : ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.range n, Complex.exp (-(q * ((k : ℂ) / (n : ℂ)) ^ 2))) / (n : ℂ)

/-- Two opposite Gaussian charges of the same width, with centers separated
transversely to the imaginary observation axis. -/
noncomputable def neutralCharge (b a s : ℝ) (p : Space) : ℝ :=
  gaussianCharge b a p - gaussianCharge b a (p - point (2*s) 0 0)

/-- The exponentially decaying charge density in the question. -/
noncomputable def exponentialCharge (x : Space) : ℝ := Real.exp (-‖x‖)

/-- The exponential model as a function of signed complex radius, with the
removable value at zero filled in by the integral formula. -/
noncomputable def expRadius (z : ℂ) : ℂ :=
  Complex.exp (-z) - 2 * ∫ t : ℝ in 0..1, Complex.exp (-(z * (t : ℂ)))

/-- The principal radial square root on the complex plane slit along the
nonpositive real axis. -/
def principalDomain : Set ℂ := {w | 0 < w.re ∨ w.im ≠ 0}

/-- The complex squared radius of the slice with squared transverse radius `c`. -/
def squaredSlice (c : ℝ) (z : ℂ) : ℂ := (c : ℂ) + z ^ 2

/-- The real Coulomb formulas and their extensions, the difference between
continuation and direct kernel substitution, and instability from density data.
Finite Gaussian expansions give complex predictions with a quadrature error
bound. The neutral two-Gaussian example compares the same real density and
potential with its complex continuation at `(0, 0, s I)`. The transverse
translation changes its second squared radius from `-s²` to `3s²`. -/
theorem main :
    (∃ F : ℂ → ℂ,
      Differentiable ℂ F ∧
      (∀ q : ℂ, F q = ∫ t : ℝ in 0..1, Complex.exp (-(q * (t : ℂ) ^ 2))) ∧
      (∀ q : ℂ, ∀ n : ℕ, 0 < n →
        ‖F q - gaussianQuadrature q n‖ ≤ 2 * ‖q‖ * Real.exp ‖q‖ / (n : ℝ)) ∧
      (∀ x y z : ℝ, F ((x : ℂ)^2 + (y : ℂ)^2 + (z : ℂ)^2) =
        (potential (gaussianCharge 1 1) (point x y z) / (2 * Real.pi) : ℝ)) ∧
      (∀ w : (ℂ × ℂ) × ℂ, AnalyticAt ℂ
        (fun z : (ℂ × ℂ) × ℂ => F (z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2)) w) ∧
      (∀ r : ℝ, F ((r : ℂ)^2) = (realProfile r : ℂ)) ∧
      (∀ s : ℝ, F (-((s : ℂ)^2)) =
        (((∫ t : ℝ in 0..1, Real.exp (s ^ 2 * t ^ 2)) : ℝ) : ℂ)) ∧
      (∀ s : ℝ, 1 ≤ s →
        Real.exp (s ^ 2 - 2) / s ^ 2 ≤ (F (-((s : ℂ)^2))).re ∧
        (F (-((s : ℂ)^2))).re ≤ Real.exp (s ^ 2)) ∧
      (∀ n : ℕ, ∀ b a : Fin n → ℝ, ∀ center : Fin n → (ℝ × ℝ) × ℝ,
        (∀ i, 0 < a i) →
        ∃ G : ((ℂ × ℂ) × ℂ) → ℂ,
          (∀ w, AnalyticAt ℂ G w) ∧
          (∀ w, G w = ∑ i, ((2 * Real.pi * b i / a i ^ 2 : ℝ) : ℂ) *
            F ((a i : ℂ)^2 * ((w.1.1 - (center i).1.1)^2 +
              (w.1.2 - (center i).1.2)^2 + (w.2 - (center i).2)^2))) ∧
          (∀ x y z : ℝ, G ((x, y), z) = (potential
            (fun p => ∑ i, gaussianCharge (b i) (a i)
              (p - point (center i).1.1 (center i).1.2 (center i).2))
            (point x y z) : ℂ))) ∧
      (∀ ε M s : ℝ, 0 < ε → 0 < M → 0 < s →
        ∃ b a : ℝ, 0 < b ∧ 0 < a ∧
          (∀ p : Space, |gaussianCharge b a p| ≤ ε) ∧
          (∀ p : Space, |potential (gaussianCharge b a) p| ≤ ε) ∧
          M < ‖((2 * Real.pi * b / a ^ 2 : ℝ) : ℂ) *
            F (-(((a * s : ℝ) : ℂ) ^ 2))‖) ∧
      (∀ ε M s : ℝ, 0 < ε → 0 < M → 0 < s →
        ∃ b a : ℝ, 0 < b ∧ 0 < a ∧
          Integrable (neutralCharge b a s) ∧ (∫ p, neutralCharge b a s p) = 0 ∧
          (∀ p : Space, |neutralCharge b a s p| ≤ ε) ∧
          (∀ p : Space, |potential (neutralCharge b a s) p| ≤ ε) ∧
          M < ‖((2 * Real.pi * b / a ^ 2 : ℝ) : ℂ) *
            (F (-(((a * s : ℝ) : ℂ) ^ 2)) - F ((3 * (a*s)^2 : ℝ) : ℂ))‖)) ∧
    (∀ s : ℝ, 0 < s → Integrable (insertedKernel s)) ∧
    Filter.Tendsto (fun s => ∫ p, insertedKernel s p) Filter.atTop (nhds 0) ∧
    Continuous exponentialCharge ∧
    (∀ x : Space, (potential exponentialCharge x : ℂ) =
      -((4 * Real.pi : ℝ) : ℂ) * expRadius (‖x‖ : ℂ)) ∧
    ¬AnalyticAt ℝ (potential exponentialCharge) 0 ∧
    Differentiable ℂ expRadius ∧
    (∀ r : ℂ, r ≠ 0 → expRadius r = Complex.exp (-r) * (1 + 2 / r) - 2 / r) ∧
    (∀ r : ℂ, 0 ≤ r.re → ‖expRadius r‖ ≤ 3) ∧
    (∀ w : ℂ, ‖expRadius (w ^ ((1 : ℂ) / 2))‖ ≤ 3) ∧
    Filter.Tendsto (fun r : ℝ => (expRadius (-(r : ℂ))).re) Filter.atTop Filter.atTop ∧
    (∀ c : ℝ, ∀ z : ℂ, squaredSlice c z ∈ principalDomain →
      AnalyticAt ℂ (fun w => expRadius (squaredSlice c w ^ ((1 : ℂ) / 2))) z ∧
      AnalyticAt ℂ (fun w => expRadius (-(squaredSlice c w ^ ((1 : ℂ) / 2)))) z) ∧
    (∀ z r : ℂ, r ^ 2 = squaredSlice 0 z ↔ r = z ∨ r = -z) ∧
    (∀ c : ℝ, 0 < c → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ¬∃ g : ℂ → ℂ, AnalyticAt ℂ g ((σ * Real.sqrt c : ℝ) * Complex.I) ∧
        ∀ᶠ z in nhds ((σ * Real.sqrt c : ℝ) * Complex.I),
          squaredSlice c z ∈ principalDomain →
          g z = expRadius (squaredSlice c z ^ ((1 : ℂ) / 2))) := by
  sorry

end OMA.S_mo_130484
