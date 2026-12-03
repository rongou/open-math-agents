import Mathlib

/-! Source: https://mathoverflow.net/questions/261275 -/

namespace OMA.S_mo_261275

open Matrix MeasureTheory ProbabilityTheory

/-- The first k+1 partial sum of the sample after subtracting its mean. -/
noncomputable def bridge (n : ℕ) (x : Fin (n+1) → ℝ) (k : Fin (n+1)) : ℝ :=
  (∑ i, if i ≤ k then x i else 0) -
    ((k.val : ℝ) + 1) / (n + 1 : ℕ) * ∑ i, x i

/-- Each row gives the coefficients of one of the centered partial sums. -/
noncomputable def bridgeMatrix (n : ℕ) (σ : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun k i => σ * ((if i ≤ k then 1 else 0) - ((k.val : ℝ) + 1) / (n + 1 : ℕ))

/-- The maximum CDF is a lower orthant probability of an explicitly
specified multivariate normal. The minimum has the reflected law.
Here the sample has a common mean μ and standard deviation σ, obtained by
scaling and translating independent standard normal coordinates. -/
theorem main :
    ∀ (n : ℕ) (μ σ a : ℝ),
      let P := Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)
      let A := bridgeMatrix n σ
      let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1))) (A * Aᵀ)
      P {x | ∀ k, bridge n (fun i => μ + σ * x i) k ≤ a} =
        G {z | ∀ k, z k ≤ a} ∧
      P {x | ∀ k, a ≤ bridge n (fun i => μ + σ * x i) k} =
        G {z | ∀ k, z k ≤ -a} := by sorry

end OMA.S_mo_261275
