import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Explicit 1D Caccioppoli energy estimate for -(a u')' + c u = 0

Source: https://mathoverflow.net/questions/409443

The asker considers the Caccioppoli energy inequality for weak solutions `u` of the elliptic
equation `∫ a_{ij} D_i u D_j φ + ∫ c u φ = 0` with `0 < λ ≤ a(x) ≤ Λ` and `c(x) ≥ 0`:
`∫_{B_r} |∇u|² dx ≤ (C / (R - r)²) ∫_{B_R \ B_r} |u|² dx` for `0 < r < R`.

This statement formalizes the exact 1D Caccioppoli inequality with the explicit constant
`C = 4 Λ² / λ²`: testing the weak equation against `φ = η² u` (with `φ' = 2 η η' u + η² u'`)
for a cutoff `η` satisfying `η ≡ 1` and `η' ≡ 0` on `[-r, r]` and `|η'| ≤ 1 / (R - r)` on
`[-R, R]`, applying Young's inequality absorbs `(λ / 2) ∫ η² (u')²` and yields
`∫_{-r}^r (u')² dx ≤ (4 Λ² / (λ² (R - r)²)) (∫_{-R}^{-r} u² dx + ∫_r^R u² dx)`.

Credit: @yhay81

Not stated: multidimensional `d ≥ 2` domains, Moser/De Giorgi iteration, or reverse doubling
bounds for `∫_{B_r} |u|²`.
-/

namespace OMA.S_mo_409443

theorem main :
    ∀ (r R lam Lam : ℝ) (a c u u' η η' : ℝ → ℝ),
      0 < r → r < R → 0 < lam → lam ≤ Lam →
      (∀ x ∈ Set.Icc (-R) R, lam ≤ a x ∧ a x ≤ Lam ∧ 0 ≤ c x) →
      (∀ x ∈ Set.Icc (-r) r, η x = 1 ∧ η' x = 0) →
      (∀ x ∈ Set.Icc (-R) R, |η' x| ≤ 1 / (R - r)) →
      ContinuousOn a (Set.Icc (-R) R) →
      ContinuousOn c (Set.Icc (-R) R) →
      ContinuousOn u (Set.Icc (-R) R) →
      ContinuousOn u' (Set.Icc (-R) R) →
      ContinuousOn η (Set.Icc (-R) R) →
      ContinuousOn η' (Set.Icc (-R) R) →
      (∫ x in (-R)..R,
        (a x * u' x * (2 * η x * η' x * u x + (η x) ^ 2 * u' x) +
          c x * u x * ((η x) ^ 2 * u x))) = 0 →
      (∫ x in (-r)..r, (u' x) ^ 2) ≤
        (4 * Lam ^ 2 / (lam ^ 2 * (R - r) ^ 2)) *
          ((∫ x in (-R)..(-r), (u x) ^ 2) + (∫ x in r..R, (u x) ^ 2)) := by
  sorry

end OMA.S_mo_409443
