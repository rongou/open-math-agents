import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic

namespace OMA.S_mo_266636

/--
The bar / Hochschild cochain differential `δ_p : C^p → C^{p+1}` for `G_m` with
coefficients in the weight-`n` character `k_std^{⊗ n}`, expressed on Laurent
coefficient tables `f : (Fin p → ℤ) → k`:
`(δ f)(t_0, ..., t_p) = t_0^n f(t_1, ..., t_p) + ∑_{j=0}^{p-1} (-1)^{j+1} f(..., t_j t_{j+1}, ...) + (-1)^{p+1} f(t_0, ..., t_{p-1})`.
-/
def barDiff {k : Type*} [CommRing k] (n : ℤ) (p : ℕ)
    (f : (Fin p → ℤ) → k) (e : Fin (p + 1) → ℤ) : k :=
  (if e 0 = n then f (e ∘ Fin.succ) else 0) +
  (∑ j : Fin p, (-1 : k) ^ (j.1 + 1) *
    (if e j.castSucc = e j.succ then f (e ∘ j.succ.succAbove) else 0)) +
  (-1 : k) ^ (p + 1) * (if e (Fin.last p) = 0 then f (e ∘ Fin.castSucc) else 0)

/--
MathOverflow 266636: Rational cohomology of the (formal) multiplicative group
`G_m` with coefficients in `k_std^{⊗ n}` (`n ≠ 0`).

For any commutative ring `k` (of any characteristic) and any nonzero integer
`n ≠ 0`:
1. In degree `0`, `ker(δ_0) = 0`: if `barDiff n 0 f = 0`, then `f = 0`.
2. In every degree `p + 1 ≥ 1`, the coefficient-extraction map
   `(s f)(e) = f (Fin.cons n e)` is an explicit contracting homotopy:
   `s (barDiff n (p + 1) f) + barDiff n p (s f) = f`.
3. Consequently, `H^p(G_m, k_std^{⊗ n}) = 0` in all degrees: every cocycle
   `barDiff n (p + 1) f = 0` is a coboundary `f = barDiff n p g`.

Credit: @yhay81
-/
theorem main :
    ∀ (k : Type*) [CommRing k] (n : ℤ), n ≠ 0 →
      (∀ f : (Fin 0 → ℤ) → k, barDiff n 0 f = 0 → f = 0) ∧
      (∀ (p : ℕ) (f : (Fin (p + 1) → ℤ) → k),
        (fun e : Fin (p + 1) → ℤ =>
          barDiff n (p + 1) f (Fin.cons n e) +
          barDiff n p (fun e' => f (Fin.cons n e')) e) = f) ∧
      (∀ (p : ℕ) (f : (Fin (p + 1) → ℤ) → k),
        barDiff n (p + 1) f = 0 →
        ∃ g : (Fin p → ℤ) → k, barDiff n p g = f) := by
  sorry

end OMA.S_mo_266636
