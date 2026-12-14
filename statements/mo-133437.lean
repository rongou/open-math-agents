import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Product of two free ultrafilters on `ℕ` is a free ultrafilter on `ℕ × ℕ`

Source: https://mathoverflow.net/questions/133437 (question body).
Credit: @yhay81

In reformulating a question about double ultrapowers of the hyperfinite `II₁`-factor,
the question states that for any two free (non-principal) ultrafilters `ω, ω'` on `ℕ`,
the product `ω × ω'` defined by
`A ∈ ω × ω' ↔ {k ∈ ℕ | {n ∈ ℕ | (k, n) ∈ A} ∈ ω'} ∈ ω`
is a free ultrafilter on `ℕ × ℕ`.

Here we formalize this statement using `Ultrafilter ℕ` and `Ultrafilter (ℕ × ℕ)`:
given ultrafilters `ω, ω' : Ultrafilter ℕ` containing no singletons (equivalently, free),
there exists `U : Ultrafilter (ℕ × ℕ)` whose membership is given by the above formula and
which contains no finite subset of `ℕ × ℕ` (in particular, no singleton).

Not stated here: the main question on embedding `(R^ω)^{ω'}` into `R^ω` for the
hyperfinite `II₁`-factor `R`.
-/

namespace OMA.S_mo_133437

theorem main : ∀ (ω ω' : Ultrafilter ℕ),
    (∀ n : ℕ, ({n} : Set ℕ) ∉ ω) →
    (∀ n : ℕ, ({n} : Set ℕ) ∉ ω') →
    ∃ U : Ultrafilter (ℕ × ℕ),
      (∀ A : Set (ℕ × ℕ), A ∈ U ↔ {k : ℕ | {n : ℕ | (k, n) ∈ A} ∈ ω'} ∈ ω) ∧
      (∀ F : Set (ℕ × ℕ), F.Finite → F ∉ U) := by
  sorry

end OMA.S_mo_133437
