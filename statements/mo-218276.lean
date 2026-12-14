import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Zeta-Determinant Theorem
Source: https://mathoverflow.net/questions/218276
Credit: @yhay81

Segal's Proposition 2.8.2 states that for an elliptic/Dirac operator `P` and
an invertible perturbation `S` with `S - id` of trace class, the
zeta-regularized determinant satisfies the multiplicativity formula
`det_ζ(P S) = det(S) * det_ζ(P)`.

We formalize this multiplicativity formula for finite-rank perturbations
`S = S_V ⊕ I_⊥` on a block-diagonal spectral decomposition: if `ζ_P : ℝ → ℝ`
is the analytic continuation of the spectral zeta function of `P`
(differentiable at `0`), and on a finite-dimensional invariant subspace of
dimension `m` the positive eigenvalues `lam i` of `P` are replaced by positive
eigenvalues `mu i` of `P S` with `∏ i, mu i = detS * ∏ i, lam i` (`detS > 0`),
then the perturbed spectral zeta function
`ζ_PS s = ζ_P s + ∑ i, ((mu i) ^ (-s) - (lam i) ^ (-s))` is differentiable at
`0` with `deriv ζ_PS 0 = deriv ζ_P 0 - Real.log detS`, and therefore
`detZeta ζ_PS = detS * detZeta ζ_P`.
-/

namespace OMA.S_mo_218276

/-- Zeta-regularized determinant `det_ζ(A) = exp(-ζ_A'(0))`. -/
noncomputable def detZeta (ζ : ℝ → ℝ) : ℝ :=
  Real.exp (-deriv ζ 0)

theorem main :
    ∀ (m : ℕ) (ζ_P : ℝ → ℝ) (lam mu : Fin m → ℝ) (detS : ℝ),
      DifferentiableAt ℝ ζ_P 0 →
      (∀ i : Fin m, 0 < lam i) →
      (∀ i : Fin m, 0 < mu i) →
      0 < detS →
      (∏ i : Fin m, mu i) = detS * (∏ i : Fin m, lam i) →
      let ζ_PS : ℝ → ℝ := fun s => ζ_P s + ∑ i : Fin m, ((mu i) ^ (-s) - (lam i) ^ (-s))
      DifferentiableAt ℝ ζ_PS 0 ∧
      deriv ζ_PS 0 = deriv ζ_P 0 - Real.log detS ∧
      detZeta ζ_PS = detS * detZeta ζ_P := by
  sorry

end OMA.S_mo_218276
