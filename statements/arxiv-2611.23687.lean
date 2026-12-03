import Mathlib

/-!
# Shifting Virasoro rational coefficients through a partition monomial

Jonas T. Hartwig and Sagar Shrivastava, *Extremal Projectors and the Virasoro Algebra*,
Lemma 3.1. https://arxiv.org/abs/2611.23687

The coefficient field is the rational function field in L₀ over ℂ(c).
In any algebra containing these coefficients and the negative Virasoro modes,
commuting a coefficient past the reversed partition monomial translates L₀
by minus the weight of the partition and fixes c.
-/

namespace OMA.S_arxiv_2611_23687

abbrev CentralField := RatFunc ℂ
abbrev Coeff := RatFunc CentralField

noncomputable scoped instance coeffField : Field Coeff := RatFunc.instField CentralField

open scoped nonZeroDivisors

noncomputable def shiftCoeff (r : CentralField) : Coeff →ₐ[CentralField] Coeff :=
  RatFunc.liftAlgHom
    ((IsScalarTower.toAlgHom CentralField (Polynomial CentralField) Coeff).comp
      (Polynomial.taylorAlgHom r))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective CentralField).comp (Polynomial.taylor_injective r)))

theorem main : ∀ {A : Type*} [Ring A] [Nontrivial A] [Algebra CentralField A]
    (coeff : Coeff →ₐ[CentralField] A) (Lneg : ℕ → A)
    (bracket : ∀ m : ℕ, coeff RatFunc.X * Lneg m - Lneg m * coeff RatFunc.X =
      algebraMap CentralField A (m : CentralField) * Lneg m)
    (n : ℕ) (parts : List ℕ) (_hpos : ∀ m ∈ parts, 0 < m)
    (_hsorted : parts.Pairwise (· ≤ ·)) (_hweight : parts.sum = n) (f : Coeff),
    (parts.reverse.map Lneg).prod * coeff f =
      coeff (shiftCoeff (-(n : CentralField)) f) * (parts.reverse.map Lneg).prod := by
  sorry

end OMA.S_arxiv_2611_23687
