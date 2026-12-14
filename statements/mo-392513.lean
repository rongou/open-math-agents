import Mathlib

/-!
# A completed Dirichlet series with a pole at two

Source: https://mathoverflow.net/questions/392513
Credit: @romechenko

Use the product of the Riemann zeta function and the normalized
Gaussian Hecke L-function for the character `z⁴ / N(z)²`. The two
standard completions satisfy reflection about `1/2). Dividing their
product by the reflection-invariant polynomial `(s - 2) * (s + 1)`
and using the gamma recurrence gives shifts `-1` and `1`. The
underlying arithmetic Dirichlet series still converges absolutely
for `Re(s) > 1`. This uses the freedom to change the gamma factors
in the question's functional equation.
-/

namespace OMA.S_mo_392513

open Filter
open scoped Topology

noncomputable def gaussianCoeff (n : ℕ) : ℂ :=
  let coords := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (∑ z ∈ (coords ×ˢ coords).filter (fun z => z.1 ^ 2 + z.2 ^ 2 = (n : ℤ)),
    ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4) / (4 * (n : ℂ) ^ 2)

noncomputable def heckeSeries (s : ℂ) : ℂ :=
  ∑' n : ℕ, gaussianCoeff (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s

noncomputable def productTerm (s : ℂ) (n : ℕ) : ℂ :=
  (∑ d ∈ (n + 1).divisors, gaussianCoeff d) / ((n + 1 : ℕ) : ℂ) ^ s

noncomputable def gammaFactor (s : ℂ) : ℂ :=
  ((Real.rpow Real.pi (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s *
    Complex.Gamma (s / 2 - 1) * Complex.Gamma (s + 1)

theorem main :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ M 2 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re →
        M s = (Real.pi : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2) * heckeSeries s) ∧
      let F := fun s : ℂ =>
        2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta s * M s / ((s - 2) * (s + 1))
      Meromorphic F ∧
      (∀ s : ℂ, F s = star (F (star (1 - s)))) ∧
      (∀ s : ℂ, 1 < s.re → Summable (fun n : ℕ => ‖productTerm s n‖)) ∧
      (∀ s : ℂ, 1 < s.re → s ≠ 2 →
        F s = gammaFactor s * ∑' n : ℕ, productTerm s n) ∧
      ∃ r : ℂ, r ≠ 0 ∧
        Tendsto (fun s : ℂ => (s - 2) * F s) (𝓝[≠] (2 : ℂ)) (𝓝 r) := by
  sorry

end OMA.S_mo_392513
