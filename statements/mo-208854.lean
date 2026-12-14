import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complex interpolation between the Wiener algebra W_n = F(L¹) and L²

Source: https://mathoverflow.net/questions/208854

The asker defines the Wiener algebra `W_n = F(L¹(ℝⁿ))` and asks for the complex interpolation
space `[W_n, L²(ℝⁿ)]_θ` for `θ ∈ (0, 1)`, suspecting that it is not `L^p(ℝⁿ)` with `p = 2 / θ`
even though `p = 2 / θ` has the right scaling homogeneity.

Transporting the Riesz–Thorin / Calderón complex interpolation `[L¹, L²]_θ = L^r` across the
Fourier transform gives `[W_n, L²]_θ = F(L^r)` with `1 / r = (1 - θ) / 1 + θ / 2 = 1 - θ / 2`,
so `r = 2 / (2 - θ) ∈ (1, 2)`. By Hausdorff–Young, `F(L^r) ↪ L^{r'}` where the conjugate
exponent is `r' = 2 / θ = p`, explaining the OP's homogeneity exponent, while `F(L^r)` is
strictly smaller than `L^{2/θ}` for every `θ ∈ (0, 1)`.

This statement formalizes:
1. The exact interpolation and Hausdorff–Young conjugate exponent identities
   `1 < r < 2 < p`, `1 / r = (1 - θ) / 1 + θ / 2`, and `1 / r + 1 / p = 1` for
   `r = 2 / (2 - θ)` and `p = 2 / θ`.
2. Quantitative and asymptotic non-equivalence of the `FL^r` and `L^{2/θ}` norms on the
   finite abelian groups `G_k = (Fin k → Bool) × (Fin k → Bool)` via the bent function
   `f_k(x, y) = (-1)^{x · y}`: `‖f_k‖_{L^p(G_k)} = 1`, Plancherel holds identically,
   `‖f̂_k‖_{ℓ^r(Ĝ_k)} = 2^{k(1 - θ)}`, and `2^{k(1 - θ)}` is unbounded as `k → ∞` for every
   `θ ∈ (0, 1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_208854

theorem main :
    ∀ (θ : ℝ), 0 < θ → θ < 1 →
      let r : ℝ := 2 / (2 - θ)
      let p : ℝ := 2 / θ
      (1 < r ∧ r < 2 ∧ 2 < p ∧ 1 / r = (1 - θ) / 1 + θ / 2 ∧ 1 / r + 1 / p = 1) ∧
      (∀ (k : ℕ),
        let chi : (Fin k → Bool) → (Fin k → Bool) → ℝ :=
          fun x y => ∏ i : Fin k, if (x i && y i) then (-1 : ℝ) else 1
        let f : (Fin k → Bool) × (Fin k → Bool) → ℝ := fun q => chi q.1 q.2
        let fhat : (Fin k → Bool) × (Fin k → Bool) → ℝ := fun ξ =>
          ((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool), f q * chi ξ.1 q.1 * chi ξ.2 q.2
        (((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool), |f q| ^ p) ^ (1 / p) = 1 ∧
        (∑ ξ : (Fin k → Bool) × (Fin k → Bool), |fhat ξ| ^ 2) =
          ((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool), |f q| ^ 2 ∧
        (∑ ξ : (Fin k → Bool) × (Fin k → Bool), |fhat ξ| ^ r) ^ (1 / r) =
          (2 : ℝ) ^ ((k : ℝ) * (1 - θ))) ∧
      (∀ (C : ℝ), ∃ (k : ℕ), C < (2 : ℝ) ^ ((k : ℝ) * (1 - θ))) := by
  sorry

end OMA.S_mo_208854
