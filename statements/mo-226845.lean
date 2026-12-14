import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries

/-!
# Lions-Magenes space `H^{1/2}_{00}` as the interpolation space `(L^2, H^1_0)_{1/2}`

Source: https://mathoverflow.net/questions/226845
Credit: @yhay81

On a smooth compact manifold with boundary `M` (modeled locally on `(0, 1)`), the half-way
interpolation space `(L^2(M), H^1_0(M))_{1/2}` is the Lions-Magenes space
`H^{1/2}_{00}(M) = {u ∈ H^{1/2}(M) : dist(x, ∂M)^{-1/2} u ∈ L^2(M)}`, which coincides with
the domain `Dom((-Δ_D)^{1/4})` of the Dirichlet Laplacian and is strictly smaller than
`H^{1/2}(M)`.

We formalize three core facts on the model interval `(0, 1)`:
1. **Spectral interpolation inequality:** for any nonnegative Dirichlet eigenvalues `λ_k ≥ 0`
   and finite mode set `S`, the `Dom((1 - Δ_D)^{1/4})` norm satisfies the exact half-way
   interpolation bound
   `(∑_{k ∈ S} (1 + λ_k)^{1/2} c_k^2)^2 ≤ (∑_{k ∈ S} c_k^2) * (∑_{k ∈ S} (1 + λ_k) c_k^2)`.
2. **Boundary-weight divergence of `1 ∈ H^{1/2}(0, 1) \ H^{1/2}_{00}(0, 1)`:** for every
   `ε ∈ (0, 1)`, `∫_{ε}^{1} (1 : ℝ)^2 / x dx = -Real.log ε`, which is unbounded as `ε → 0⁺`.
3. **Dirichlet-Laplacian spectral divergence of `1`:** the odd sine-series coefficients
   `c_{2m+1} = 2√2 / ((2m+1)π)` of `u ≡ 1` on `(0, 1)` satisfy
   `¬ Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 2)`,
   showing `1 ∉ Dom((-Δ_D)^{1/4}) = (L^2(0, 1), H^1_0(0, 1))_{1/2}`.
-/

namespace OMA.S_mo_226845

/-- Spectral half-interpolation inequality for `(L^2, H^1_0)_{1/2} = Dom((1 - Δ_D)^{1/4})`,
together with both the Lions-Magenes `x^{-1}` weight divergence and the Dirichlet-sine
spectral divergence witnessing `1 ∈ H^{1/2}(0, 1) \ H^{1/2}_{00}(0, 1)`. -/
theorem main :
    (∀ (lam c : ℕ → ℝ) (S : Finset ℕ),
      (∀ k, 0 ≤ lam k) →
      (∑ k ∈ S, Real.sqrt (1 + lam k) * (c k) ^ 2) ^ 2 ≤
        (∑ k ∈ S, (c k) ^ 2) * (∑ k ∈ S, (1 + lam k) * (c k) ^ 2)) ∧
    ((∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∫ x in ε..1, (1 : ℝ) ^ 2 / x = -Real.log ε) ∧
      (∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ M < ∫ x in ε..1, (1 : ℝ) ^ 2 / x)) ∧
    (¬ Summable (fun m : ℕ =>
      ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 2)) := by
  sorry

end OMA.S_mo_226845
