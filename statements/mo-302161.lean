import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Data.Complex.Basic

/-!
# Normality of an affinoid algebra is not preserved under reduction

Source: https://mathoverflow.net/questions/302161

Credit: @yhay81

The question asks whether properties such as normality of a `K`-affinoid algebra `𝒜`
(with `R`-flat unit ball `𝒜°`) are preserved by its reduction `𝒜̃ = 𝒜° / 𝔪 𝒜°`.

As shown in the comment (accepted by the asker), normality is NOT preserved: taking
`K = ℂ((t))`, `R = ℂ[[t]]`, and the flat family `𝒜° = ℂ[[t]]{T₁, T₂} / (T₂² - T₁³ - t)`,
the generic fiber (`t ≠ 0`) is smooth (hence regular and normal), whereas the reduction
at `t = 0` is the cuspidal cubic ring `𝒜̃ = ℂ[T₁, T₂] / (T₂² - T₁³) ≃ ℂ[u², u³] =
{f ∈ ℂ[u] | coeff₁(f) = 0}`, which is not integrally closed (since `u = u³ / u²` is
integral over `𝒜̃` via `X² - u² = 0` but does not lie in `𝒜̃`).

We formalize both halves of this counterexample:
1. Smoothness of the generic fiber: for any field `K` of characteristic `0` and `t ≠ 0`,
   the Jacobian ideal `(T₂² - T₁³ - t, -3 T₁², 2 T₂)` in `K[T₁][T₂]` contains `1`.
2. Non-normality of the reduction: the cuspidal cubic subring
   `CuspRing = {f : ℂ[X] | f.coeff 1 = 0} ≃ ℂ[T₁, T₂] / (T₂² - T₁³)` is not integrally
   closed (`¬ IsIntegrallyClosed CuspRing`).
-/

namespace OMA.S_mo_302161

open Polynomial

/-- The reduction `𝒜̃ = ℂ[T₁, T₂] / (T₂² - T₁³) ≃ ℂ[X², X³]` as a subring of `ℂ[X]`. -/
def CuspRing : Subring (Polynomial ℂ) where
  carrier := {f : Polynomial ℂ | f.coeff 1 = 0}
  mul_mem' {a b} ha hb := by
    change (a * b).coeff 1 = 0
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [ha, hb]
  one_mem' := by
    change (1 : Polynomial ℂ).coeff 1 = 0
    simp [Polynomial.coeff_one]
  add_mem' {a b} ha hb := by
    change (a + b).coeff 1 = 0
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    simp [ha, hb]
  zero_mem' := by
    change (0 : Polynomial ℂ).coeff 1 = 0
    simp
  neg_mem' {a} ha := by
    change (-a).coeff 1 = 0
    change a.coeff 1 = 0 at ha
    simp [ha]

theorem main :
    (∀ (K : Type) [Field K] [CharZero K] (t : K), t ≠ 0 →
      ∃ a b c : Polynomial (Polynomial K),
        a * (X ^ 2 - C (X ^ 3) - C (C t)) +
        b * (-(3 : Polynomial (Polynomial K)) * C (X ^ 2)) +
        c * ((2 : Polynomial (Polynomial K)) * X) = 1) ∧
    ¬ IsIntegrallyClosed CuspRing := by
  sorry

end OMA.S_mo_302161
