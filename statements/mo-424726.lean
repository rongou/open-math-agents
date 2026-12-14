import Mathlib.Data.Real.Archimedean

/-!
# Order-embedding of `ℝ_{≥ 0}` into `(ℕ → ℕ, <*)` via `f_r(n) = ⌊r * n⌋`

Source: https://mathoverflow.net/questions/424726, third comment on the question ("The
functions $f_r(n) = \text{integer part of } rn$ are ordered in your sense and are in
bijection with real numbers $r$.").

With the eventual dominance strict order `f <* g := ∃ N : ℕ, ∀ n : ℕ, N < n → f n < g n`
defined in the question body, we formalize that the map `r ↦ (fun n : ℕ => ⌊r * (n : ℝ)⌋₊)`
from nonnegative reals to `ℕ → ℕ` is strictly order-preserving (hence injective).

Credit: @yhay81

Not stated here: the question's main set-theoretic problem on the existence of a choiceless
order-preserving surjection from `ℕ → ℕ` to `ω₁`.
-/

namespace OMA.S_mo_424726

noncomputable def beattyFn (r : ℝ) (n : ℕ) : ℕ :=
  ⌊r * (n : ℝ)⌋₊

def EventuallyLt (f g : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → f n < g n

theorem main :
    (∀ r s : ℝ, 0 ≤ r → r < s → EventuallyLt (beattyFn r) (beattyFn s)) ∧
    (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → beattyFn r = beattyFn s → r = s) := by
  sorry

end OMA.S_mo_424726
