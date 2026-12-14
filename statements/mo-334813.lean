import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Constant in the estimate on the Green's function of the Laplacian

Source: https://mathoverflow.net/questions/334813
Credit: @yhay81

For a Green's function `G` on an `n`-dimensional Riemannian manifold `(M^n, g)` (`n ≥ 3`)
satisfying `|G(p, q)| ≤ A · d(p, q)^{2 - n}`, the question asks how the constant `A` depends
on the metric under a conformal change satisfying `C⁻¹ d(p, q) ≤ d'(p, q) ≤ C d(p, q)`.

We prove the two exact transformation laws:
1. Under constant rescaling `g' = λ² g` (`λ > 0`), where `d' = λ d` and `G' = λ^{2 - n} G`,
   the bound `|G'(p, q)| ≤ A · d'(p, q)^{2 - n}` holds with the exact same constant `A`.
2. Under a quasi-isometric conformal change `g' = u^{4/(n-2)} g` (`u > 0`, `C > 0`) with
   `C⁻¹ ≤ u(x)^{2/(n-2)} ≤ C`, `C⁻¹ d(p, q) ≤ d'(p, q) ≤ C d(p, q)`, and conformal Green's
   function transformation `G'(p, q) = u(p)⁻¹ u(q)⁻¹ G(p, q)`, the bound transforms to
   `|G'(p, q)| ≤ C^{2(n - 2)} · A · d'(p, q)^{2 - n}`.
-/

namespace OMA.S_mo_334813

theorem main :
    ∀ {M : Type} (n : ℕ) (A : ℝ) (d G : M → M → ℝ),
      3 ≤ n → 0 ≤ A →
      (∀ p q : M, 0 < d p q → |G p q| ≤ A * (d p q) ^ ((2 : ℝ) - (n : ℝ))) →
      (∀ (lam : ℝ), 0 < lam →
        ∀ p q : M, 0 < d p q →
          |lam ^ ((2 : ℝ) - (n : ℝ)) * G p q| ≤ A * (lam * d p q) ^ ((2 : ℝ) - (n : ℝ))) ∧
      (∀ (C : ℝ) (u : M → ℝ) (d' : M → M → ℝ),
        0 < C →
        (∀ x : M, 0 < u x) →
        (∀ x : M, C⁻¹ ≤ (u x) ^ ((2 : ℝ) / ((n : ℝ) - 2))) →
        (∀ p q : M, 0 < d p q → C⁻¹ * d p q ≤ d' p q ∧ d' p q ≤ C * d p q) →
        ∀ p q : M, 0 < d p q →
          |(u p)⁻¹ * (u q)⁻¹ * G p q| ≤
            C ^ (2 * ((n : ℝ) - 2)) * A * (d' p q) ^ ((2 : ℝ) - (n : ℝ))) := by
  sorry

end OMA.S_mo_334813
