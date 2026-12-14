import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Spectral Green's operator for the periodic fractional Laplacian on the torus

Source: https://mathoverflow.net/questions/304404
Credit: @yhay81

The question asks whether the Green's function of the spectral fractional
Laplacian `(-Δ_T)^{α/2} v = ∑_{k ≥ 0} λ_k^{α/2} ⟨v, e_k⟩ e_k` on a hypercube
with periodic boundary conditions (a torus `T^d`) is given by
`∑_{k ≥ 0} λ_k^{-α/2} e_k(x) e_k(y)`. As explained in the accepted answer:
1. Because the periodic Laplacian has eigenvalue `λ_0 = 0` (corresponding to
   the constant eigenfunction `e_0 = 1`), the spectral operator `(-Δ_T)^{α/2}`
   has a nontrivial kernel containing `e_0` for every `α > 0`, so it is NOT
   invertible on the full space.
2. Restricted to the orthogonal complement of constants (`c 0 = 0`), where
   `λ_k > 0` for `k ≥ 1`, the spectral inverse `G^{(α)}_T` multiplying the
   `k`-th mode by `λ_k^{-α/2}` is a two-sided inverse to `(-Δ_T)^{α/2}`.
3. Each nonzero spectral multiplier `λ_k^{-α/2}` (`k ≥ 1`) equals the
   compensated heat-kernel Laplace transform
   `∫ t in Set.Ioi 0, Real.exp (-t * λ_k^{α/2}) = λ_k^{-α/2}`.

We formalize all three statements in spectral (Fourier-coefficient) form.
-/

open MeasureTheory Set

namespace OMA.S_mo_304404

/-- Spectral fractional Laplacian on Fourier coefficient sequences `ℕ → ℝ`. -/
noncomputable def spectralFracLap (lam : ℕ → ℝ) (α : ℝ) (c : ℕ → ℝ) : ℕ → ℝ :=
  fun k => (lam k) ^ (α / 2) * c k

/-- Spectral Green's inverse on the orthogonal complement of constants (`c 0 = 0`). -/
noncomputable def spectralGreen (lam : ℕ → ℝ) (α : ℝ) (c : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then 0 else (lam k) ^ (-(α / 2)) * c k

theorem main :
    ∀ (lam : ℕ → ℝ) (α : ℝ),
      0 < α → lam 0 = 0 → (∀ k : ℕ, 0 < k → 0 < lam k) →
      (¬ Function.Injective (spectralFracLap lam α)) ∧
      (∀ c : ℕ → ℝ, c 0 = 0 →
        spectralFracLap lam α (spectralGreen lam α c) = c ∧
        spectralGreen lam α (spectralFracLap lam α c) = c) ∧
      (∀ k : ℕ, 0 < k →
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam k) ^ (α / 2) * t) = (lam k) ^ (-(α / 2))) := by
  sorry

end OMA.S_mo_304404
