import Mathlib

/-!
# A Paley–Wiener theorem for a Volterra equation on compact operators

Asked by Quentin at https://mathoverflow.net/questions/443105
-/

namespace OMA.S_mo_443105

open MeasureTheory

/-- The Bochner Laplace transform with the sign convention used in the question. -/
noncomputable def laplaceTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℝ → E →L[ℂ] E) (z : ℂ) : E →L[ℂ] E :=
  ∫ t in Set.Ici (0 : ℝ), Complex.exp (-z * (t : ℂ)) • k t ∂volume

/--
Asked by Quentin at https://mathoverflow.net/questions/443105

For an integrable compact-operator kernel on a complex Banach space, does
invertibility of the identity minus its Laplace transform throughout the closed
right half-plane imply global integrability of the Volterra resolvent?

The question refers to the solution and cites the finite-dimensional
Paley–Wiener theorem in Gripenberg, Londen and Staffans, Chapter 2, Theorem 4.1.
That reference defines the resolvent in Theorem 3.1 and Definition 3.2 in the
locally integrable class. Accordingly, `r` is Bochner integrable on each
`[0, T]`, including at zero. The displayed equation in the question holds for
every nonnegative `t`, and the following sentence specifies that every slice
is Bochner integrable and that the product is operator composition. Both
requirements are explicit. The complex operator space comes from the complex
scalar in the Laplace formula, and `IsUnit` means two-sided invertibility with
respect to the identity endomorphism of `E`. Lebesgue measure and restrictions
to nonnegative times implement the stated integration ranges. The Bochner
Laplace formula and the question’s reference to `L¹` give the Bochner meaning
of the norm-integrability conditions on `k` and `r`.

Not stated here: the Hilbert–Schmidt special case and the weaker exponentially
weighted conclusion, which are both subsumed by the main question. The
necessity implication is already given in the question.

As a numerical check, for `E = ℂ` and `k(t) = a exp(-t)` with `a = 1/2` and
`a = 2`, midpoint quadrature at `t = 0, 1/4, 1, 3` agreed with the Volterra
equation for `r(t) = a exp((a - 1)t)` to within `2 × 10⁻⁷`. The same quadrature
matched the finite-interval norm integrals of `r` on `[0, 5]`, `[0, 10]` and
`[0, 40]` to within `2 × 10⁻⁷` relative error. The first case tends to total
mass one. In the second case the mass grows and the exact transform
`a / (1 + z)` gives noninvertibility at `z = 1`.
-/
theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (k r : ℝ → E →L[ℂ] E),
      (∀ t ≥ 0, IsCompactOperator (k t)) →
      IntegrableOn k (Set.Ici 0) volume →
      (∀ T ≥ 0, IntegrableOn r (Set.Icc 0 T) volume) →
      (∀ t ≥ 0, IntervalIntegrable (fun s => (k (t - s)).comp (r s)) volume 0 t) →
      (∀ t ≥ 0, r t = k t + ∫ s in 0..t, (k (t - s)).comp (r s) ∂volume) →
      (∀ z : ℂ, 0 ≤ z.re → IsUnit (1 - laplaceTransform k z)) →
      IntegrableOn r (Set.Ici 0) volume := by
  sorry

end OMA.S_mo_443105

