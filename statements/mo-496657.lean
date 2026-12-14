import Mathlib.Algebra.DirectSum.Basic

/-!
# Countable shift direct sums in a bounded graded setting force vanishing

Source: https://mathoverflow.net/questions/496657 (third comment on the question).

In the third comment on the question about presentability of the bounded derived category
`D^b(X)`, the commenter argues that if `D^b(X)` admitted countable direct sums, then for any
object `M` the direct sum `N := ⨁_{n ∈ ℤ} M[n]` would have `π_m(N) = 0` for some sufficiently
large `m`, forcing `π_{m - n}(M) = 0` for every `n ∈ ℤ` and hence `M = 0`.

Here the homotopy/cohomology groups `π_k(M)` are modeled as a `ℤ`-indexed family of additive
abelian groups `M : ℤ → Type`, and the `m`-th group of the shift direct sum `⨁_{n ∈ ℤ} M[n]`
is `DirectSum ℤ (fun n : ℤ => M (m - n))`. The theorem states that if this direct sum is a
`Subsingleton` for some `m : ℤ`, then `M k` is a `Subsingleton` for every `k : ℤ`.

Credit: @yhay81

Not stated here: the `∞`-category `D^b(X)`, its presentability, or the empty-scheme conclusion.
-/

namespace OMA.S_mo_496657

theorem main :
    ∀ (M : ℤ → Type) [∀ k, AddCommGroup (M k)],
      (∃ m : ℤ, Subsingleton (DirectSum ℤ (fun n : ℤ => M (m - n)))) →
      ∀ k : ℤ, Subsingleton (M k) := by
  sorry

end OMA.S_mo_496657
