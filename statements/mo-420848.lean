import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Non-reflexivity of the cotangent sheaf of symmetric products of surfaces

Source: https://mathoverflow.net/questions/420848
Credit: @yhay81

The question asks when the cotangent sheaf `Ω` of the `n`-th symmetric product
`X^{(n)} = X^n / S_n` of a smooth surface `X` is reflexive. As explained in
the comments, for every `n ≥ 2`, `Ω` is never reflexive: locally on
`A^{2n} / S_n` with coordinate ring `A = k[x_1, y_1, ..., x_n, y_n]` over a
field `k` of characteristic `0`, sections of the reflexive hull of `Ω`
correspond to `S_n`-invariant 1-forms on `A`, whereas sections of `Ω` itself
correspond to `A^{S_n}`-linear combinations `∑_r g_r d(f_r)` with
`g_r, f_r ∈ A^{S_n}`. The `S_n`-invariant 1-form
`ω = ∑_{1 ≤ i < j ≤ n} (y_j - y_i) d(x_j - x_i)` lies in the reflexive hull
but is not of the form `∑_r g_r d(f_r)`.

We model `A = MvPolynomial (Fin n × Bool) k` (with `(i, false)` for `x_i` and
`(i, true)` for `y_i`), 1-forms as `Fin n × Bool → A`, and the differential
`df` as `fun p => MvPolynomial.pderiv p f`. We state the existence of a field
`k` of characteristic `0` and `n ≥ 2` for which every `S_n`-invariant 1-form
is an `A^{S_n}`-linear combination of differentials of `S_n`-invariant
polynomials, and disprove it (`OMA.disproof`).
-/

open MvPolynomial

namespace OMA.S_mo_420848

/-- The `S_n`-action on `k[x_1, y_1, ..., x_n, y_n]` permuting the `Fin n` index. -/
noncomputable def permAct {k : Type} [CommRing k] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n × Bool) k →ₐ[k] MvPolynomial (Fin n × Bool) k :=
  MvPolynomial.rename (fun p : Fin n × Bool => (σ p.1, p.2))

/-- A polynomial in `k[x_1, y_1, ..., x_n, y_n]` is `S_n`-invariant. -/
def IsSymPoly {k : Type} [CommRing k] {n : ℕ} (f : MvPolynomial (Fin n × Bool) k) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permAct σ f = f

/-- A 1-form `∑_p ω(p) dX_p` is `S_n`-invariant. -/
def IsSymForm {k : Type} [CommRing k] {n : ℕ}
    (ω : Fin n × Bool → MvPolynomial (Fin n × Bool) k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (p : Fin n × Bool), permAct σ (ω p) = ω (σ p.1, p.2)

theorem main :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (n : ℕ),
      2 ≤ n ∧
      ∀ (ω : Fin n × Bool → MvPolynomial (Fin n × Bool) k),
        IsSymForm ω →
        ∃ (m : ℕ) (g f : Fin m → MvPolynomial (Fin n × Bool) k),
          (∀ r : Fin m, IsSymPoly (g r) ∧ IsSymPoly (f r)) ∧
          (∀ p : Fin n × Bool, ω p = ∑ r : Fin m, g r * MvPolynomial.pderiv p (f r)) := by
  sorry

end OMA.S_mo_420848
