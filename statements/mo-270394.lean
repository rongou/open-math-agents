import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Finite-dimensionality of formal power series quotient containing variable powers
Source: https://mathoverflow.net/questions/270394 (question body)

Let `K` be a field, `R = MvPowerSeries (Fin n) K`, and `I` an ideal of `R` generated
by `f : Fin n → R` such that for some `k > 0` and `a : Fin n → Fin n → R`,
`∑ j, a i j * f j = (MvPowerSeries.X i) ^ k` for all `i : Fin n`. Then `R ⧸ I` is
finite-dimensional over `K` (`Module.Finite K (R ⧸ I)`).

Credit: @yhay81

This formalizes the remark in the question body that the identities
`∑ j, a_{ij} f_j = x_i^k` imply `R / I` has finite dimension over `K`; it does not
address the question's main problem of giving a constructive proof that `f₁, ..., fₙ`
is regular or that the socle of `R / I` has dimension one.
-/

namespace OMA.S_mo_270394

theorem main :
    ∀ (K : Type) [Field K] (n k : ℕ), 0 < k →
      ∀ (f : Fin n → MvPowerSeries (Fin n) K)
        (a : Fin n → Fin n → MvPowerSeries (Fin n) K),
        (∀ i : Fin n, ∑ j : Fin n, a i j * f j = (MvPowerSeries.X i) ^ k) →
        Module.Finite K (MvPowerSeries (Fin n) K ⧸ Ideal.span (Set.range f)) := by
  sorry

end OMA.S_mo_270394
